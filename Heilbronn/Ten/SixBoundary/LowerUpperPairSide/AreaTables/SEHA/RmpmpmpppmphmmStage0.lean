module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpHmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123171/1000000),(661487/1000000)), ((6629/62500),(201211/500000)), ((135501/250000),(860833/1000000)), ((606311/1000000),(907/1000)), ((123409/250000),(199193/250000)), ((641551/1000000),(1)), ((330041/1000000),(132353/200000)), ((7701/62500),(137657/500000)), ((149259/250000),(881351/1000000)), ((188021/500000),(784871/1000000)), ((6629/62500),(610409/1000000)), ((378567/1000000),(852991/1000000)), ((838527/1000000),(1)), ((123177/1000000),(61693/125000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,2,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) true,
   Bracket.fact (2,6,7) false, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (2,4,6) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,8) false,
   Bracket.fact (1,6,7) true, Bracket.fact (1,6,8) true, Bracket.fact (3,6,7) false,
   Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(88704094413/125000000000)⟩, ⟨areaIndex (4,6,9),false,(117485506873/200000000000)⟩, ⟨areaIndex (4,5,9),false,(96434361091/125000000000)⟩,
   ⟨areaIndex (3,4,6),false,(508377405331/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(22671838193/31250000000)⟩, ⟨areaIndex (2,4,9),false,(3764591689/7812500000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(31366611/62500000)⟩, ⟨areaIndex (1,5,9),false,(7392837897/7812500000)⟩,
   ⟨areaIndex (1,4,9),false,(211549010939/250000000000)⟩, ⟨areaIndex (1,4,5),false,(199193/250000)⟩, ⟨areaIndex (1,3,5),false,(61883503/62500000)⟩,
   ⟨areaIndex (1,3,4),false,(164736708277/250000000000)⟩, ⟨areaIndex (1,2,9),false,(46563963917/125000000000)⟩, ⟨areaIndex (1,2,8),false,(643811164079/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(754769/1000000)⟩, ⟨areaIndex (1,2,4),false,(754769/1000000)⟩, ⟨areaIndex (1,2,3),false,(684575483/1000000000)⟩,
   ⟨areaIndex (0,4,9),false,(109603254773/125000000000)⟩, ⟨areaIndex (0,4,6),false,(652895316657/1000000000000)⟩, ⟨areaIndex (0,3,6),false,(140148582089/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(876829/1000000)⟩, ⟨areaIndex (0,3,4),false,(7979171287/12500000000)⟩, ⟨areaIndex (0,2,4),false,(852942542569/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(872832692329/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(40229643353/62500000000)⟩, ⟨areaIndex (0,1,5),false,(176427639919/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(13265587969/20000000000)⟩, ⟨areaIndex (0,1,3),false,(380143416243/500000000000)⟩, ⟨areaIndex (0,1,2),false,(499269881503/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(24953398531/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(123409/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(88677801043/250000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(149211076847/1000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(31875574799/62500000000)⟩, ⟨areaIndex (0,2,3),true,(4812935157/12500000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (88704094413/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (117485506873/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (96434361091/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (508377405331/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (22671838193/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (3764591689/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31366611/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7392837897/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (211549010939/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (199193/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61883503/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (164736708277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46563963917/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (643811164079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (754769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (754769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (684575483/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109603254773/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (652895316657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (140148582089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (876829/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (7979171287/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (852942542569/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (872832692329/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (40229643353/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (176427639919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (13265587969/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (380143416243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (499269881503/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (24953398531/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (88677801043/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (149211076847/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (31875574799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (4812935157/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,2,3) 6

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,2,5) 6

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (1,3,4) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (4,5,9) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨1,2,3,5,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,0,1,3,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,0,1,4,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,0,1,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,0,1,6,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨6,0,2,3,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 1 2 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 3 1 2 4 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 0 2 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 3 2 4 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 6 0 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 8 0 2 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 8 0 2 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 3 0 1 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 4 0 1 3 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 0 3 6 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 3 6 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 6 0 1 3 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 6 0 1 4 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 7 0 1 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 7 1 4 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 7 1 2 8 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 1 2 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 5 8 0 1 2 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,1,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,6,7)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,3,6)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,2,4,6)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,5,6)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,6,7)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,5,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (3,5,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (3,6,7,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,5,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def terms69 : SignedPoly := [((1),[(0,1,2),(1,2,8)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(0,1,8)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((1),[(0,4,9),(2,4,9)]), ((1156/625),[(0,4,9)]), ((1156/625),[(0,2,4)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 0)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms74 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-20164/15625),[(4,8,9)]), ((20164/15625),[(2,4,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (0,1,4) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,3,4) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,3,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,3,6) 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,4,6) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (0,5,9) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (1,2,7) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,2,8) 6

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,3,8) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,4) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,3,8) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (2,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (2,5,9) 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (3,5,9) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (3,6,8) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,5,6,7,8⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 1 3 0 5 7 9

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 1 3 2 5 8 9

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 1 7 2 3 5 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 2 4 1 3 7 8

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 2 8 0 1 3 5

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 5 8 0 1 2 3

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 5 9 1 2 4 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 7 8 2 3 4 5

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (0,1,2,6)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,1,3,5)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (0,4,7,8)

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (1,4,7,9)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .fan (3,4,6) 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 0 8 1 2 4 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 2 5 3 6 8 9

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 4 9 0 1 2 3

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (2,3,7,8)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (1,5,8,9)

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 2 6 0 1 5 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   clause69_holds S hs,
   clause70_holds S hs,
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 87, 69],⟨areaIndex (0,1,6),false,(31327/100000)⟩⟩, .regular ⟨.polynomial 1,[29, 82, 64],⟨areaIndex (0,1,7),false,(574287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 83, 59],⟨areaIndex (0,2,7),false,(686833/1000000)⟩⟩, .regular ⟨.polynomial 3,[21, 80, 38],⟨areaIndex (0,8,9),false,(504827/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 73, 68],⟨areaIndex (2,3,6),false,(31161/62500)⟩⟩, .regular ⟨.polynomial 5,[20, 74, 56],⟨areaIndex (1,5,6),false,(568769/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 69, 53],⟨areaIndex (1,4,7),false,(472947/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 43, 39],⟨areaIndex (4,5,9),true,(285813/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[101, 84, 100, 93, 31],⟨areaIndex (0,1,9),true,(25743/100000)⟩⟩, .regular ⟨.polynomial 9,[102, 84, 100, 95, 7],⟨areaIndex (0,2,5),true,(79853/500000)⟩⟩,
   .regular ⟨.polynomial 10,[90, 86, 89, 87, 32],⟨areaIndex (0,8,9),true,(70879/500000)⟩⟩, .regular ⟨.polynomial 11,[104, 76, 102, 82, 26],⟨areaIndex (0,1,3),true,(145457/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(145457/500000)⟩, ⟨areaIndex (0,8,9),true,(70879/500000)⟩, ⟨areaIndex (0,2,5),true,(79853/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25743/100000)⟩, ⟨areaIndex (4,5,9),true,(285813/1000000)⟩, ⟨areaIndex (1,4,7),false,(472947/1000000)⟩,
   ⟨areaIndex (1,5,6),false,(568769/1000000)⟩, ⟨areaIndex (2,3,6),false,(31161/62500)⟩, ⟨areaIndex (0,8,9),false,(504827/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(686833/1000000)⟩, ⟨areaIndex (0,1,7),false,(574287/1000000)⟩, ⟨areaIndex (0,1,6),false,(31327/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[105, 77, 103, 83, 40],⟨areaIndex (1,2,5),true,(144401/500000)⟩⟩, .regular ⟨.polynomial 12,[0, 77, 82, 78, 30],⟨areaIndex (1,5,6),true,(66757/500000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 83, 101, 85, 43],⟨areaIndex (2,3,6),true,(123691/1000000)⟩⟩, .regular ⟨.polynomial 14,[103, 84, 102, 85, 44],⟨areaIndex (2,4,6),true,(14697/100000)⟩⟩,
   .regular ⟨.polynomial 15,[109, 69, 104, 84, 32],⟨areaIndex (0,2,7),true,(111451/500000)⟩⟩, .regular ⟨.polynomial 16,[110, 69, 105, 83, 33],⟨areaIndex (0,2,9),true,(165973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[105, 86, 1, 87, 47],⟨areaIndex (2,6,7),true,(9349/100000)⟩⟩, .regular ⟨.polynomial 18,[102, 62, 100, 64, 39],⟨areaIndex (3,5,7),true,(32283/250000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 0, 83, 78, 31],⟨areaIndex (2,3,7),true,(101571/1000000)⟩⟩, .regular ⟨.polynomial 20,[92, 65, 86, 76, 27],⟨areaIndex (1,3,9),true,(7497/50000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 57, 83, 74, 31],⟨areaIndex (2,4,8),true,(30663/250000)⟩⟩, .regular ⟨.polynomial 22,[77, 59, 76, 15, 28],⟨areaIndex (4,5,7),true,(4701/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4701/31250)⟩, ⟨areaIndex (2,4,8),true,(30663/250000)⟩, ⟨areaIndex (1,3,9),true,(7497/50000)⟩,
   ⟨areaIndex (2,3,7),true,(101571/1000000)⟩, ⟨areaIndex (3,5,7),true,(32283/250000)⟩, ⟨areaIndex (2,6,7),true,(9349/100000)⟩,
   ⟨areaIndex (0,2,9),true,(165973/1000000)⟩, ⟨areaIndex (0,2,7),true,(111451/500000)⟩, ⟨areaIndex (2,4,6),true,(14697/100000)⟩,
   ⟨areaIndex (2,3,6),true,(123691/1000000)⟩, ⟨areaIndex (1,5,6),true,(66757/500000)⟩, ⟨areaIndex (1,2,5),true,(144401/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[115, 69, 107, 10, 35],⟨areaIndex (0,5,6),true,(51403/500000)⟩⟩, .regular ⟨.polynomial 24,[79, 56, 75, 17, 29],⟨areaIndex (4,5,8),true,(19983/200000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 57, 70, 60, 26],⟨areaIndex (3,5,8),true,(25503/200000)⟩⟩, .regular ⟨.polynomial 26,[114, 72, 2, 12, 47],⟨areaIndex (2,5,6),true,(110251/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[97, 73, 92, 0, 23],⟨areaIndex (1,5,6),true,(150017/1000000)⟩⟩, .regular ⟨.polynomial 27,[98, 74, 93, 1, 23],⟨areaIndex (2,3,6),true,(131503/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 65, 107, 69, 26],⟨areaIndex (3,4,8),true,(20559/200000)⟩⟩, .regular ⟨.polynomial 29,[107, 63, 104, 67, 33],⟨areaIndex (0,7,9),true,(117293/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 125, 82, 20, 88, 123, 38],⟨areaIndex (0,1,8),true,(583/6250)⟩⟩, .regular ⟨.polynomial 31,[103, 114, 86, 21, 101, 117, 57],⟨areaIndex (1,4,7),true,(74953/500000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 97, 87, 22, 112, 105, 46],⟨areaIndex (0,2,7),true,(231167/1000000)⟩⟩, .regular ⟨.polynomial 33,[88, 13, 71, 106, 87, 98, 47],⟨areaIndex (2,7,9),true,(49957/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(49957/500000)⟩, ⟨areaIndex (0,2,7),true,(231167/1000000)⟩, ⟨areaIndex (1,4,7),true,(74953/500000)⟩,
   ⟨areaIndex (0,1,8),true,(583/6250)⟩, ⟨areaIndex (0,7,9),true,(117293/1000000)⟩, ⟨areaIndex (3,4,8),true,(20559/200000)⟩,
   ⟨areaIndex (2,3,6),true,(131503/1000000)⟩, ⟨areaIndex (1,5,6),true,(150017/1000000)⟩, ⟨areaIndex (2,5,6),true,(110251/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25503/200000)⟩, ⟨areaIndex (4,5,8),true,(19983/200000)⟩, ⟨areaIndex (0,5,6),true,(51403/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[124, 96, 89, 126, 114, 105, 33],⟨areaIndex (1,4,6),true,(119427/1000000)⟩⟩, .regular ⟨.polynomial 35,[90, 4, 115, 104, 2, 98, 60],⟨areaIndex (1,7,8),true,(126637/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[90, 5, 114, 105, 20, 99, 61],⟨areaIndex (1,8,9),true,(137809/500000)⟩⟩, .regular ⟨.polynomial 37,[131, 94, 115, 110, 30, 98, 63],⟨areaIndex (1,4,9),true,(6677/20000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 93, 103, 128, 121, 110, 47],⟨areaIndex (0,1,7),true,(100059/500000)⟩⟩, .regular ⟨.polynomial 39,[123, 94, 84, 129, 122, 25, 48],⟨areaIndex (0,6,7),true,(43361/250000)⟩⟩,
   .regular ⟨.polynomial 40,[85, 19, 83, 26, 84, 95, 49],⟨areaIndex (6,7,8),true,(3177/31250)⟩⟩, .regular ⟨.polynomial 41,[108, 130, 126, 112, 134, 13, 71],⟨areaIndex (2,5,6),true,(27021/200000)⟩⟩,
   .regular ⟨.polynomial 42,[136, 93, 4, 131, 120, 113, 69],⟨areaIndex (2,4,6),true,(188817/1000000)⟩⟩, .regular ⟨.polynomial 43,[137, 9, 121, 113, 36, 98, 54],⟨areaIndex (0,2,7),true,(145027/500000)⟩⟩,
   .regular ⟨.polynomial 44,[107, 10, 81, 114, 7, 99, 55],⟨areaIndex (2,7,8),true,(133261/1000000)⟩⟩, .regular ⟨.polynomial 45,[114, 83, 8, 100, 113, 84, 40],⟨areaIndex (2,8,9),true,(127347/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(127347/1000000)⟩, ⟨areaIndex (2,7,8),true,(133261/1000000)⟩, ⟨areaIndex (0,2,7),true,(145027/500000)⟩,
   ⟨areaIndex (2,4,6),true,(188817/1000000)⟩, ⟨areaIndex (2,5,6),true,(27021/200000)⟩, ⟨areaIndex (6,7,8),true,(3177/31250)⟩,
   ⟨areaIndex (0,6,7),true,(43361/250000)⟩, ⟨areaIndex (0,1,7),true,(100059/500000)⟩, ⟨areaIndex (1,4,9),true,(6677/20000)⟩,
   ⟨areaIndex (1,8,9),true,(137809/500000)⟩, ⟨areaIndex (1,7,8),true,(126637/1000000)⟩, ⟨areaIndex (1,4,6),true,(119427/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[141, 83, 114, 125, 30, 109, 73],⟨areaIndex (2,4,8),true,(158349/1000000)⟩⟩, .regular ⟨.polynomial 47,[142, 82, 117, 123, 8, 99, 46],⟨areaIndex (1,5,8),true,(25663/250000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 131, 113],⟨areaIndex (0,1,3),true,(193059/500000)⟩⟩, .regular ⟨.polynomial 49,[18, 128, 112],⟨areaIndex (0,1,4),true,(3491/12500)⟩⟩,
   .regular ⟨.polynomial 50,[6, 133, 31],⟨areaIndex (0,2,3),true,(3877/8000)⟩⟩, .regular ⟨.polynomial 51,[133, 130, 22],⟨areaIndex (0,3,4),true,(57759/200000)⟩⟩,
   .regular ⟨.polynomial 52,[134, 128, 27],⟨areaIndex (0,3,5),true,(62703/200000)⟩⟩, .regular ⟨.polynomial 53,[136, 13, 98],⟨areaIndex (0,3,6),true,(89861/250000)⟩⟩,
   .regular ⟨.polynomial 54,[137, 24, 96],⟨areaIndex (0,3,9),true,(303293/1000000)⟩⟩, .regular ⟨.polynomial 55,[126, 121, 27],⟨areaIndex (1,2,3),true,(317503/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 21, 13],⟨areaIndex (1,2,4),true,(100311/250000)⟩⟩, .regular ⟨.polynomial 57,[128, 30, 15],⟨areaIndex (1,2,5),true,(189061/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(189061/500000)⟩, ⟨areaIndex (1,2,4),true,(100311/250000)⟩, ⟨areaIndex (1,2,3),true,(317503/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(303293/1000000)⟩, ⟨areaIndex (0,3,6),true,(89861/250000)⟩, ⟨areaIndex (0,3,5),true,(62703/200000)⟩,
   ⟨areaIndex (0,3,4),true,(57759/200000)⟩, ⟨areaIndex (0,2,3),true,(3877/8000)⟩, ⟨areaIndex (0,1,4),true,(3491/12500)⟩,
   ⟨areaIndex (0,1,3),true,(193059/500000)⟩, ⟨areaIndex (1,5,8),true,(25663/250000)⟩, ⟨areaIndex (2,4,8),true,(158349/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[129, 120, 41],⟨areaIndex (1,2,7),true,(27949/100000)⟩⟩, .regular ⟨.polynomial 59,[124, 27, 108],⟨areaIndex (1,3,4),true,(167953/500000)⟩⟩,
   .regular ⟨.polynomial 60,[125, 24, 103],⟨areaIndex (1,3,8),true,(312637/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 25, 96],⟨areaIndex (1,5,7),true,(322289/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[43, 117, 111],⟨areaIndex (2,3,4),true,(287571/1000000)⟩⟩, .regular ⟨.polynomial 63,[118, 29, 101],⟨areaIndex (2,4,9),true,(142957/500000)⟩⟩,
   .regular ⟨.polynomial 64,[116, 19, 99],⟨areaIndex (2,5,7),true,(319261/1000000)⟩⟩, .regular ⟨.polynomial 65,[117, 19, 98],⟨areaIndex (2,5,9),true,(313347/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[48, 108, 100],⟨areaIndex (3,5,9),true,(78783/250000)⟩⟩, .regular ⟨.polynomial 67,[112, 110, 26],⟨areaIndex (3,6,8),true,(17979/62500)⟩⟩,
   .regular ⟨.polynomial 68,[46, 106, 102],⟨areaIndex (4,5,9),true,(21027/62500)⟩⟩, .support 69 ⟨areaIndex (0,1,2), areaIndex (1,2,8), areaIndex (0,1,8), (1023/1000)⟩ [164, 85] ⟨areaIndex (0,1,8),true,(20683/200000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(20683/200000)⟩, ⟨areaIndex (4,5,9),true,(21027/62500)⟩, ⟨areaIndex (3,6,8),true,(17979/62500)⟩,
   ⟨areaIndex (3,5,9),true,(78783/250000)⟩, ⟨areaIndex (2,5,9),true,(313347/1000000)⟩, ⟨areaIndex (2,5,7),true,(319261/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(142957/500000)⟩, ⟨areaIndex (2,3,4),true,(287571/1000000)⟩, ⟨areaIndex (1,5,7),true,(322289/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(312637/1000000)⟩, ⟨areaIndex (1,3,4),true,(167953/500000)⟩, ⟨areaIndex (1,2,7),true,(27949/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 70 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [11, 85] ⟨areaIndex (1,7,9),true,(177717/1000000)⟩, .regular ⟨.polynomial 71,[121],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 72,[9],⟨areaIndex (2,4,5),false,(712429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[104, 144, 162, 165, 103, 99],⟨areaIndex (0,3,6),false,(137857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,1,5, false⟩,[105, 145, 163, 166, 167, 91],⟨areaIndex (1,5,6),false,(228131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[106, 146, 164, 167, 24, 19],⟨areaIndex (2,3,6),true,(149413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[107, 147, 165, 168, 32, 17],⟨areaIndex (2,6,7),true,(10609/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[108, 148, 166, 169, 25, 17, 14],⟨areaIndex (3,4,6),true,(148401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[109, 149, 167, 170, 158, 46, 133],⟨areaIndex (4,6,7),true,(69123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[110, 150, 168, 171, 155, 31, 131],⟨areaIndex (5,6,8),true,(94797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[111, 151, 169, 172, 50, 9, 46],⟨areaIndex (6,7,9),true,(117643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,8,9, true⟩,[112, 152, 170, 173, 72, 44, 35],⟨areaIndex (6,8,9),true,(3153/20000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(3153/20000)⟩, ⟨areaIndex (6,7,9),true,(117643/1000000)⟩, ⟨areaIndex (5,6,8),true,(94797/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(69123/500000)⟩, ⟨areaIndex (3,4,6),true,(148401/500000)⟩, ⟨areaIndex (2,6,7),true,(10609/100000)⟩,
   ⟨areaIndex (2,3,6),true,(149413/1000000)⟩, ⟨areaIndex (1,5,6),false,(228131/500000)⟩, ⟨areaIndex (0,3,6),false,(137857/200000)⟩,
   ⟨areaIndex (2,4,5),false,(712429/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(177717/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[112, 147, 165, 43, 110, 105],⟨areaIndex (0,5,7),false,(17637/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[113, 148, 166, 44, 114, 102],⟨areaIndex (1,2,7),false,(57817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[114, 149, 167, 45, 177, 97],⟨areaIndex (1,5,7),false,(736529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[114, 148, 164, 15, 41, 26, 140],⟨areaIndex (2,7,8),true,(146777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[110, 57, 165, 168, 31, 164],⟨areaIndex (0,8,9),true,(145297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[111, 58, 166, 169, 182, 31, 30],⟨areaIndex (1,2,8),true,(302419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[112, 59, 167, 170, 177, 12, 45],⟨areaIndex (2,6,8),true,(57589/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,6, false⟩,[113, 60, 168, 171, 15, 94],⟨areaIndex (3,6,8),false,(281253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[114, 61, 169, 172, 110, 138],⟨areaIndex (4,8,9),false,(75973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[17, 136, 51, 174, 117, 180],⟨areaIndex (0,2,7),false,(156189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[18, 137, 52, 175, 39, 139],⟨areaIndex (3,5,7),true,(2124/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[10, 128, 167, 169, 185, 66, 155],⟨areaIndex (1,6,8),true,(25129/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(25129/250000)⟩, ⟨areaIndex (3,5,7),true,(2124/15625)⟩, ⟨areaIndex (0,2,7),false,(156189/250000)⟩,
   ⟨areaIndex (4,8,9),false,(75973/125000)⟩, ⟨areaIndex (3,6,8),false,(281253/500000)⟩, ⟨areaIndex (2,6,8),true,(57589/500000)⟩,
   ⟨areaIndex (1,2,8),true,(302419/1000000)⟩, ⟨areaIndex (0,8,9),true,(145297/1000000)⟩, ⟨areaIndex (2,7,8),true,(146777/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(736529/1000000)⟩, ⟨areaIndex (1,2,7),false,(57817/100000)⟩, ⟨areaIndex (0,5,7),false,(17637/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[11, 129, 168, 170, 42, 144, 143],⟨areaIndex (3,4,8),true,(11881/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[114, 19, 161, 166, 158, 48, 0],⟨areaIndex (4,6,8),true,(13173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[114, 53, 61, 167, 109, 24, 146],⟨areaIndex (3,5,6),false,(421761/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,5, true⟩,[114, 55, 70, 168, 109, 24],⟨areaIndex (4,5,6),false,(681833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[14, 21, 160, 169, 191, 90, 175],⟨areaIndex (0,5,6),true,(8353/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[113, 148, 67, 164, 167, 156, 35],⟨areaIndex (2,7,9),true,(60113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[113, 7, 38, 165, 44, 160],⟨areaIndex (2,3,7),true,(4351/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[114, 76, 53, 40, 169, 158, 35],⟨areaIndex (2,8,9),true,(81287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[114, 78, 54, 165, 46, 39, 162],⟨areaIndex (2,3,8),true,(338763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[112, 152, 158, 2, 198, 54, 53],⟨areaIndex (0,1,7),true,(29891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[113, 153, 159, 3, 46, 171, 168],⟨areaIndex (1,5,7),true,(210961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[114, 154, 160, 4, 17, 44, 168],⟨areaIndex (1,7,8),true,(172507/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(172507/1000000)⟩, ⟨areaIndex (1,5,7),true,(210961/500000)⟩, ⟨areaIndex (0,1,7),true,(29891/100000)⟩,
   ⟨areaIndex (2,3,8),true,(338763/1000000)⟩, ⟨areaIndex (2,8,9),true,(81287/500000)⟩, ⟨areaIndex (2,3,7),true,(4351/40000)⟩,
   ⟨areaIndex (2,7,9),true,(60113/500000)⟩, ⟨areaIndex (0,5,6),true,(8353/62500)⟩, ⟨areaIndex (4,5,6),false,(681833/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(421761/500000)⟩, ⟨areaIndex (4,6,8),true,(13173/125000)⟩, ⟨areaIndex (3,4,8),true,(11881/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[115, 155, 161, 5, 17, 38, 10],⟨areaIndex (6,7,8),true,(8811/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[35, 14, 42, 6, 196, 53, 8],⟨areaIndex (0,6,7),true,(95831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[36, 83, 160, 5, 197, 54, 9],⟨areaIndex (0,6,8),true,(67751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[116, 147, 9, 164, 127, 124],⟨areaIndex (1,2,7),false,(21413/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[117, 148, 10, 165, 119, 167],⟨areaIndex (2,3,7),false,(145099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[118, 149, 11, 166, 38, 117],⟨areaIndex (2,5,7),false,(291109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[119, 150, 12, 167, 168, 43],⟨areaIndex (4,5,7),true,(80101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[1, 148, 27, 165, 208, 206, 9],⟨areaIndex (0,1,8),true,(155601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[2, 149, 28, 166, 131, 4],⟨areaIndex (1,2,8),false,(119831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 150, 29, 167, 175, 22],⟨areaIndex (3,5,8),true,(16571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[122, 149, 14, 168, 44, 173],⟨areaIndex (2,3,8),false,(662547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,0,4, false⟩,[122, 38, 162, 166, 141, 138],⟨areaIndex (0,4,7),false,(529499/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(529499/1000000)⟩, ⟨areaIndex (2,3,8),false,(662547/1000000)⟩, ⟨areaIndex (3,5,8),true,(16571/125000)⟩,
   ⟨areaIndex (1,2,8),false,(119831/200000)⟩, ⟨areaIndex (0,1,8),true,(155601/1000000)⟩, ⟨areaIndex (4,5,7),true,(80101/500000)⟩,
   ⟨areaIndex (2,5,7),false,(291109/500000)⟩, ⟨areaIndex (2,3,7),false,(145099/500000)⟩, ⟨areaIndex (1,2,7),false,(21413/40000)⟩,
   ⟨areaIndex (0,6,8),true,(67751/500000)⟩, ⟨areaIndex (0,6,7),true,(95831/500000)⟩, ⟨areaIndex (6,7,8),true,(8811/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[123, 39, 163, 167, 175, 54, 169],⟨areaIndex (2,7,9),true,(12829/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[22, 39, 51, 3, 176, 53, 170],⟨areaIndex (2,8,9),true,(10509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[30, 13, 163, 165, 167, 4],⟨areaIndex (3,5,7),true,(136657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,5,6, true⟩,[124, 40, 159, 42, 23, 123],⟨areaIndex (5,6,7),false,(591719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,6, true⟩,[31, 154, 160, 161, 79, 33, 173],⟨areaIndex (2,6,7),true,(55527/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[1, 16, 158, 43, 173, 45, 172],⟨areaIndex (3,4,8),true,(125031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[126, 42, 157, 44, 171, 57],⟨areaIndex (3,5,8),true,(16631/125000)⟩⟩, .support 73 ⟨areaIndex (0,4,9), areaIndex (2,4,9), areaIndex (0,2,4), (1156/625)⟩ [203, 132] ⟨areaIndex (0,2,4),true,(102639/200000)⟩,
   .support 74 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [163, 133] ⟨areaIndex (2,4,8),true,(87411/500000)⟩, .regular ⟨.polynomial 1,[23, 210, 192],⟨areaIndex (0,1,3),true,(48491/100000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 207, 191],⟨areaIndex (0,1,4),true,(341601/1000000)⟩⟩, .regular ⟨.polynomial 76,[211, 208, 5],⟨areaIndex (0,3,4),true,(311031/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(311031/1000000)⟩, ⟨areaIndex (0,1,4),true,(341601/1000000)⟩, ⟨areaIndex (0,1,3),true,(48491/100000)⟩,
   ⟨areaIndex (2,4,8),true,(87411/500000)⟩, ⟨areaIndex (0,2,4),true,(102639/200000)⟩, ⟨areaIndex (3,5,8),true,(16631/125000)⟩,
   ⟨areaIndex (3,4,8),true,(125031/1000000)⟩, ⟨areaIndex (2,6,7),true,(55527/500000)⟩, ⟨areaIndex (5,6,7),false,(591719/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(136657/1000000)⟩, ⟨areaIndex (2,8,9),true,(10509/62500)⟩, ⟨areaIndex (2,7,9),true,(12829/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 77,[212, 206, 5],⟨areaIndex (0,3,5),true,(39881/125000)⟩⟩, .regular ⟨.polynomial 78,[214, 23, 176],⟨areaIndex (0,3,6),true,(188831/500000)⟩⟩,
   .regular ⟨.polynomial 79,[211, 23, 36],⟨areaIndex (0,4,6),true,(166943/500000)⟩⟩, .regular ⟨.polynomial 80,[209, 46, 166],⟨areaIndex (0,5,9),true,(331297/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[205, 200, 58],⟨areaIndex (1,2,3),true,(335413/1000000)⟩⟩, .regular ⟨.polynomial 81,[206, 197, 12],⟨areaIndex (1,2,7),true,(148527/500000)⟩⟩,
   .regular ⟨.polynomial 82,[207, 42, 47],⟨areaIndex (1,2,8),true,(154347/500000)⟩⟩, .regular ⟨.polynomial 83,[202, 31, 180],⟨areaIndex (1,3,8),true,(358507/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[37, 193, 187],⟨areaIndex (2,3,4),true,(11791/40000)⟩⟩, .regular ⟨.polynomial 85,[38, 53, 182],⟨areaIndex (2,3,8),true,(43569/125000)⟩⟩,
   .regular ⟨.polynomial 86,[195, 21, 178],⟨areaIndex (2,4,9),true,(31429/100000)⟩⟩, .regular ⟨.polynomial 87,[193, 21, 174],⟨areaIndex (2,5,9),true,(11067/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(11067/31250)⟩, ⟨areaIndex (2,4,9),true,(31429/100000)⟩, ⟨areaIndex (2,3,8),true,(43569/125000)⟩,
   ⟨areaIndex (2,3,4),true,(11791/40000)⟩, ⟨areaIndex (1,3,8),true,(358507/1000000)⟩, ⟨areaIndex (1,2,8),true,(154347/500000)⟩,
   ⟨areaIndex (1,2,7),true,(148527/500000)⟩, ⟨areaIndex (1,2,3),true,(335413/1000000)⟩, ⟨areaIndex (0,5,9),true,(331297/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(166943/500000)⟩, ⟨areaIndex (0,3,6),true,(188831/500000)⟩, ⟨areaIndex (0,3,5),true,(39881/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 88,[21, 184, 176],⟨areaIndex (3,5,9),true,(322657/1000000)⟩⟩, .regular ⟨.polynomial 89,[188, 186, 36],⟨areaIndex (3,6,8),true,(5109/15625)⟩⟩,
   .regular ⟨.polynomial 7,[31, 182, 178],⟨areaIndex (4,5,9),true,(173101/500000)⟩⟩, .regular ⟨.polynomial 8,[240, 223, 16, 129, 170],⟨areaIndex (0,1,9),true,(293481/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[235, 224, 130, 13, 171],⟨areaIndex (0,6,9),true,(879/6250)⟩⟩, .regular ⟨.polynomial 91,[242, 213, 19, 218, 166],⟨areaIndex (0,1,6),true,(103777/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 193, 231, 195, 74],⟨areaIndex (3,5,7),true,(68341/500000)⟩⟩, .regular ⟨.polynomial 19,[14, 0, 214, 209, 162],⟨areaIndex (2,3,7),true,(55743/500000)⟩⟩,
   .regular ⟨.polynomial 92,[15, 191, 12, 207, 33],⟨areaIndex (1,3,9),true,(38313/200000)⟩⟩, .regular ⟨.polynomial 93,[198, 194, 26, 196, 61],⟨areaIndex (3,5,7),true,(136737/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[23, 11, 230, 95, 177],⟨areaIndex (1,4,9),true,(90469/200000)⟩⟩, .regular ⟨.polynomial 22,[209, 191, 208, 8, 160],⟨areaIndex (4,5,7),true,(162087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(162087/1000000)⟩, ⟨areaIndex (1,4,9),true,(90469/200000)⟩, ⟨areaIndex (3,5,7),true,(136737/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(38313/200000)⟩, ⟨areaIndex (2,3,7),true,(55743/500000)⟩, ⟨areaIndex (3,5,7),true,(68341/500000)⟩,
   ⟨areaIndex (0,1,6),true,(103777/1000000)⟩, ⟨areaIndex (0,6,9),true,(879/6250)⟩, ⟨areaIndex (0,1,9),true,(293481/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(173101/500000)⟩, ⟨areaIndex (3,6,8),true,(5109/15625)⟩, ⟨areaIndex (3,5,9),true,(322657/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[201, 187, 11, 74, 156],⟨areaIndex (3,5,8),true,(134053/1000000)⟩⟩, .regular ⟨.polynomial 27,[226, 202, 221, 113, 152],⟨areaIndex (1,5,6),true,(154653/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 203, 222, 114, 81],⟨areaIndex (2,3,6),true,(42249/250000)⟩⟩, .regular ⟨.polynomial 95,[11, 16, 235, 225, 168],⟨areaIndex (0,2,9),true,(46319/250000)⟩⟩,
   .regular ⟨.polynomial 31,[101, 241, 213, 30, 22, 28, 184],⟨areaIndex (1,4,7),true,(200273/1000000)⟩⟩, .regular ⟨.polynomial 96,[236, 8, 193, 31, 25, 224, 172],⟨areaIndex (0,7,9),true,(65321/500000)⟩⟩,
   .regular ⟨.polynomial 97,[212, 9, 193, 25, 18, 22, 173],⟨areaIndex (2,8,9),true,(7109/40000)⟩⟩, .regular ⟨.polynomial 34,[35, 223, 216, 13, 241, 232, 69],⟨areaIndex (1,4,6),true,(33343/250000)⟩⟩,
   .regular ⟨.polynomial 98,[19, 26, 20, 227, 219, 57, 90],⟨areaIndex (1,7,9),true,(5789/31250)⟩⟩, .regular ⟨.polynomial 36,[22, 49, 241, 26, 5, 226, 188],⟨areaIndex (1,8,9),true,(164353/500000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 219, 209, 38, 247, 121, 173],⟨areaIndex (0,6,7),true,(25009/125000)⟩⟩, .regular ⟨.polynomial 99,[230, 38, 208, 108, 27, 220, 174],⟨areaIndex (1,7,8),true,(2706/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2706/15625)⟩, ⟨areaIndex (0,6,7),true,(25009/125000)⟩, ⟨areaIndex (1,8,9),true,(164353/500000)⟩,
   ⟨areaIndex (1,7,9),true,(5789/31250)⟩, ⟨areaIndex (1,4,6),true,(33343/250000)⟩, ⟨areaIndex (2,8,9),true,(7109/40000)⟩,
   ⟨areaIndex (0,7,9),true,(65321/500000)⟩, ⟨areaIndex (1,4,7),true,(200273/1000000)⟩, ⟨areaIndex (0,2,9),true,(46319/250000)⟩,
   ⟨areaIndex (2,3,6),true,(42249/250000)⟩, ⟨areaIndex (1,5,6),true,(154653/1000000)⟩, ⟨areaIndex (3,5,8),true,(134053/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 41,[233, 255, 35, 237, 259, 9, 196],⟨areaIndex (2,5,6),true,(14459/100000)⟩⟩, .regular ⟨.polynomial 42,[38, 218, 14, 256, 245, 238, 194],⟨areaIndex (2,4,6),true,(107491/500000)⟩⟩,
   .regular ⟨.polynomial 43,[39, 49, 246, 32, 22, 223, 179],⟨areaIndex (0,2,7),true,(32767/100000)⟩⟩, .regular ⟨.polynomial 44,[232, 50, 206, 33, 5, 224, 180],⟨areaIndex (2,7,8),true,(148167/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[42, 222, 39, 33, 263, 30, 183],⟨areaIndex (0,2,8),true,(177753/1000000)⟩⟩, .regular ⟨.polynomial 101,[266, 16, 36, 247, 43, 223, 197],⟨areaIndex (1,5,8),true,(26051/200000)⟩⟩,
   .regular ⟨.polynomial 102,[115, 205, 235, 30, 35, 27, 182],⟨areaIndex (2,4,8),true,(23397/125000)⟩⟩, .regular ⟨.polynomial 103,[34, 208, 223, 3, 229, 216, 101],⟨areaIndex (4,7,8),true,(3001/31250)⟩⟩,
   .regular ⟨.polynomial 104,[26, 263, 245],⟨areaIndex (0,1,2),true,(289777/1000000)⟩⟩, .regular ⟨.polynomial 105,[47, 203, 188],⟨areaIndex (0,3,5),false,(429041/500000)⟩⟩,
   .regular ⟨.polynomial 52,[258, 252, 21],⟨areaIndex (0,3,5),true,(320053/1000000)⟩⟩, .regular ⟨.polynomial 54,[260, 17, 219],⟨areaIndex (0,3,9),true,(158321/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(158321/500000)⟩, ⟨areaIndex (0,3,5),true,(320053/1000000)⟩, ⟨areaIndex (0,3,5),false,(429041/500000)⟩,
   ⟨areaIndex (0,1,2),true,(289777/1000000)⟩, ⟨areaIndex (4,7,8),true,(3001/31250)⟩, ⟨areaIndex (2,4,8),true,(23397/125000)⟩,
   ⟨areaIndex (1,5,8),true,(26051/200000)⟩, ⟨areaIndex (0,2,8),true,(177753/1000000)⟩, ⟨areaIndex (2,7,8),true,(148167/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32767/100000)⟩, ⟨areaIndex (2,4,6),true,(107491/500000)⟩, ⟨areaIndex (2,5,6),true,(14459/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 106,[257, 252, 4],⟨areaIndex (0,4,7),true,(17627/62500)⟩⟩, .regular ⟨.polynomial 55,[250, 245, 22],⟨areaIndex (1,2,3),true,(88749/250000)⟩⟩,
   .regular ⟨.polynomial 56,[251, 18, 12],⟨areaIndex (1,2,4),true,(220677/500000)⟩⟩, .regular ⟨.polynomial 57,[252, 25, 14],⟨areaIndex (1,2,5),true,(392243/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[247, 23, 231],⟨areaIndex (1,3,4),true,(386273/1000000)⟩⟩, .regular ⟨.polynomial 60,[248, 17, 226],⟨areaIndex (1,3,8),true,(22449/62500)⟩⟩,
   .regular ⟨.polynomial 107,[25, 21, 222],⟨areaIndex (1,4,9),true,(478521/1000000)⟩⟩, .regular ⟨.polynomial 62,[35, 240, 234],⟨areaIndex (2,3,4),true,(148743/500000)⟩⟩,
   .regular ⟨.polynomial 65,[238, 25, 219],⟨areaIndex (2,5,9),true,(14549/40000)⟩⟩, .regular ⟨.polynomial 66,[35, 229, 221],⟨areaIndex (3,5,9),true,(322737/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[34, 226, 222],⟨areaIndex (4,5,9),true,(348087/1000000)⟩⟩, .support 70 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [53, 204] ⟨areaIndex (1,7,9),true,(37777/200000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(37777/200000)⟩, ⟨areaIndex (4,5,9),true,(348087/1000000)⟩, ⟨areaIndex (3,5,9),true,(322737/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14549/40000)⟩, ⟨areaIndex (2,3,4),true,(148743/500000)⟩, ⟨areaIndex (1,4,9),true,(478521/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(22449/62500)⟩, ⟨areaIndex (1,3,4),true,(386273/1000000)⟩, ⟨areaIndex (1,2,5),true,(392243/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(220677/500000)⟩, ⟨areaIndex (1,2,3),true,(88749/250000)⟩, ⟨areaIndex (0,4,7),true,(17627/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 72,[4],⟨areaIndex (2,4,5),false,(351257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[222, 262, 280, 43, 22, 55],⟨areaIndex (2,6,7),true,(7273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[223, 263, 281, 44, 14, 41, 249],⟨areaIndex (3,6,9),true,(76509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[224, 264, 282, 45, 14, 34, 248],⟨areaIndex (4,6,7),true,(148193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,9, true⟩,[225, 265, 283, 46, 272, 9, 53],⟨areaIndex (4,6,9),true,(41561/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[226, 266, 284, 47, 271, 23, 247],⟨areaIndex (5,6,8),true,(99939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[227, 267, 285, 48, 36, 6, 77],⟨areaIndex (6,7,9),true,(28003/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[227, 262, 280, 93, 22, 223],⟨areaIndex (0,2,7),false,(623853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[228, 263, 281, 94, 226, 22],⟨areaIndex (0,5,7),false,(17283/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[228, 262, 278, 85, 30, 63, 254],⟨areaIndex (2,7,8),true,(77257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[225, 27, 279, 29, 230, 20, 214],⟨areaIndex (1,3,8),false,(154391/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[225, 77, 280, 283, 23, 279],⟨areaIndex (0,8,9),true,(73621/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(73621/500000)⟩, ⟨areaIndex (1,3,8),false,(154391/250000)⟩, ⟨areaIndex (2,7,8),true,(77257/500000)⟩,
   ⟨areaIndex (0,5,7),false,(17283/25000)⟩, ⟨areaIndex (0,2,7),false,(623853/1000000)⟩, ⟨areaIndex (6,7,9),true,(28003/200000)⟩,
   ⟨areaIndex (5,6,8),true,(99939/1000000)⟩, ⟨areaIndex (4,6,9),true,(41561/100000)⟩, ⟨areaIndex (4,6,7),true,(148193/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(76509/500000)⟩, ⟨areaIndex (2,6,7),true,(7273/62500)⟩, ⟨areaIndex (2,4,5),false,(351257/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[226, 78, 281, 284, 27, 22, 21],⟨areaIndex (1,2,8),true,(160681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[227, 79, 282, 285, 292, 46, 35],⟨areaIndex (2,6,8),true,(121843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[130, 249, 39, 287, 27, 251],⟨areaIndex (3,5,7),true,(68409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,6,9, false⟩,[87, 31, 279, 284, 58, 10, 8],⟨areaIndex (6,8,9),true,(188533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[7, 241, 280, 282, 58, 50, 268],⟨areaIndex (1,6,8),true,(102743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[226, 50, 273, 278, 32, 79],⟨areaIndex (0,1,6),true,(105241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[227, 51, 274, 279, 271, 35, 84],⟨areaIndex (4,6,8),true,(22029/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[227, 41, 47, 280, 222, 137, 259],⟨areaIndex (3,5,6),false,(420993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,2,3, true⟩,[100, 18, 272, 281, 229, 99],⟨areaIndex (2,3,6),false,(248567/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[96, 7, 4, 282, 10, 94],⟨areaIndex (3,6,8),false,(3441/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[225, 7, 107, 277, 32, 272],⟨areaIndex (2,3,7),true,(57119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[12, 256, 47, 278, 227, 276],⟨areaIndex (1,4,7),false,(223239/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(223239/500000)⟩, ⟨areaIndex (2,3,7),true,(57119/500000)⟩, ⟨areaIndex (3,6,8),false,(3441/6250)⟩,
   ⟨areaIndex (2,3,6),false,(248567/500000)⟩, ⟨areaIndex (3,5,6),false,(420993/500000)⟩, ⟨areaIndex (4,6,8),true,(22029/200000)⟩,
   ⟨areaIndex (0,1,6),true,(105241/1000000)⟩, ⟨areaIndex (1,6,8),true,(102743/1000000)⟩, ⟨areaIndex (6,8,9),true,(188533/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(68409/500000)⟩, ⟨areaIndex (2,6,8),true,(121843/1000000)⟩, ⟨areaIndex (1,2,8),true,(160681/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[129, 249, 48, 42, 31, 264, 263],⟨areaIndex (3,4,8),true,(13003/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[224, 264, 270, 2, 40, 87, 86],⟨areaIndex (0,1,7),true,(337733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[225, 265, 271, 3, 34, 283, 280],⟨areaIndex (1,5,7),true,(424539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[226, 266, 272, 4, 14, 33, 280],⟨areaIndex (1,7,8),true,(184643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[227, 267, 273, 5, 14, 74, 9],⟨areaIndex (6,7,8),true,(152493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[226, 257, 100, 274, 28, 225],⟨areaIndex (2,5,7),false,(579359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[227, 258, 101, 275, 276, 31],⟨areaIndex (4,5,7),true,(162451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[1, 256, 21, 273, 46, 314, 5],⟨areaIndex (0,1,8),true,(5121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[2, 257, 22, 274, 239, 112],⟨areaIndex (1,2,8),false,(598387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[3, 258, 23, 275, 151, 112],⟨areaIndex (2,3,8),false,(165599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[229, 30, 269, 273, 281, 83, 275],⟨areaIndex (2,7,9),true,(133481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[15, 29, 81, 70, 282, 38, 276],⟨areaIndex (2,8,9),true,(198133/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(198133/1000000)⟩, ⟨areaIndex (2,7,9),true,(133481/1000000)⟩, ⟨areaIndex (2,3,8),false,(165599/250000)⟩,
   ⟨areaIndex (1,2,8),false,(598387/1000000)⟩, ⟨areaIndex (0,1,8),true,(5121/31250)⟩, ⟨areaIndex (4,5,7),true,(162451/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(579359/1000000)⟩, ⟨areaIndex (6,7,8),true,(152493/1000000)⟩, ⟨areaIndex (1,7,8),true,(184643/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(424539/1000000)⟩, ⟨areaIndex (0,1,7),true,(337733/1000000)⟩, ⟨areaIndex (3,4,8),true,(13003/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[14, 7, 269, 271, 273, 71],⟨areaIndex (3,5,7),true,(139873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[229, 21, 260, 31, 274, 39],⟨areaIndex (3,5,8),true,(68201/500000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 317, 299],⟨areaIndex (0,1,2),true,(291241/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 312, 294],⟨areaIndex (0,1,3),true,(523733/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 309, 293],⟨areaIndex (0,1,4),true,(21867/62500)⟩⟩, .regular ⟨.polynomial 76,[313, 310, 16],⟨areaIndex (0,3,4),true,(31603/100000)⟩⟩,
   .regular ⟨.polynomial 77,[314, 308, 4],⟨areaIndex (0,3,5),true,(161201/500000)⟩⟩, .regular ⟨.polynomial 80,[309, 31, 266],⟨areaIndex (0,5,9),true,(166621/500000)⟩⟩,
   .regular ⟨.polynomial 81,[305, 296, 42],⟨areaIndex (1,2,7),true,(9449/31250)⟩⟩, .regular ⟨.polynomial 83,[300, 17, 278],⟨areaIndex (1,3,8),true,(370643/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[23, 291, 285],⟨areaIndex (2,3,4),true,(150119/500000)⟩⟩, .regular ⟨.polynomial 86,[292, 12, 275],⟨areaIndex (2,4,9),true,(319481/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(319481/1000000)⟩, ⟨areaIndex (2,3,4),true,(150119/500000)⟩, ⟨areaIndex (1,3,8),true,(370643/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9449/31250)⟩, ⟨areaIndex (0,5,9),true,(166621/500000)⟩, ⟨areaIndex (0,3,5),true,(161201/500000)⟩,
   ⟨areaIndex (0,3,4),true,(31603/100000)⟩, ⟨areaIndex (0,1,4),true,(21867/62500)⟩, ⟨areaIndex (0,1,3),true,(523733/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(291241/1000000)⟩, ⟨areaIndex (3,5,8),true,(68201/500000)⟩, ⟨areaIndex (3,5,7),true,(139873/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 87,[290, 12, 271],⟨areaIndex (2,5,9),true,(384133/1000000)⟩⟩, .regular ⟨.polynomial 108,[288, 284, 45],⟨areaIndex (3,4,6),true,(334193/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[13, 282, 274],⟨areaIndex (3,5,9),true,(325873/1000000)⟩⟩, .regular ⟨.polynomial 89,[286, 284, 22],⟨areaIndex (3,6,8),true,(338493/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 280, 276],⟨areaIndex (4,5,9),true,(348451/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 321, 12, 85, 268],⟨areaIndex (0,1,9),true,(39121/125000)⟩⟩,
   .regular ⟨.polynomial 91,[15, 310, 14, 315, 263],⟨areaIndex (0,1,6),true,(55357/500000)⟩⟩, .regular ⟨.polynomial 17,[334, 10, 76, 316, 276],⟨areaIndex (2,6,7),true,(58679/500000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 19, 311, 306, 259],⟨areaIndex (2,3,7),true,(57667/500000)⟩⟩, .regular ⟨.polynomial 92,[67, 288, 11, 304, 23],⟨areaIndex (1,3,9),true,(201561/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[295, 291, 20, 293, 36],⟨areaIndex (3,5,7),true,(14027/100000)⟩⟩, .regular ⟨.polynomial 94,[18, 11, 327, 68, 274],⟨areaIndex (1,4,9),true,(245079/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(245079/500000)⟩, ⟨areaIndex (3,5,7),true,(14027/100000)⟩, ⟨areaIndex (1,3,9),true,(201561/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57667/500000)⟩, ⟨areaIndex (2,6,7),true,(58679/500000)⟩, ⟨areaIndex (0,1,6),true,(55357/500000)⟩,
   ⟨areaIndex (0,1,9),true,(39121/125000)⟩, ⟨areaIndex (4,5,9),true,(348451/1000000)⟩, ⟨areaIndex (3,6,8),true,(338493/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(325873/1000000)⟩, ⟨areaIndex (3,4,6),true,(334193/1000000)⟩, ⟨areaIndex (2,5,9),true,(384133/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[306, 288, 305, 7, 257],⟨areaIndex (4,5,7),true,(162521/1000000)⟩⟩, .regular ⟨.polynomial 25,[298, 284, 10, 55, 253],⟨areaIndex (3,5,8),true,(34211/250000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 299, 318, 85, 41],⟨areaIndex (1,5,6),true,(39219/250000)⟩⟩, .regular ⟨.polynomial 27,[324, 300, 319, 86, 178],⟨areaIndex (2,3,6),true,(17093/100000)⟩⟩,
   .regular ⟨.polynomial 95,[10, 16, 332, 322, 265],⟨areaIndex (0,2,9),true,(97217/500000)⟩⟩, .regular ⟨.polynomial 31,[74, 338, 310, 25, 20, 23, 281],⟨areaIndex (1,4,7),true,(212309/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[75, 330, 311, 34, 21, 335, 42],⟨areaIndex (0,2,8),true,(189049/1000000)⟩⟩, .regular ⟨.polynomial 96,[334, 9, 291, 27, 23, 322, 270],⟨areaIndex (0,7,9),true,(17161/125000)⟩⟩,
   .regular ⟨.polynomial 34,[132, 320, 313, 13, 79, 329, 60],⟨areaIndex (1,4,6),true,(135051/1000000)⟩⟩, .regular ⟨.polynomial 99,[324, 86, 302, 78, 23, 314, 268],⟨areaIndex (1,7,8),true,(37031/200000)⟩⟩,
   .regular ⟨.polynomial 110,[18, 21, 301, 93, 67, 312, 188],⟨areaIndex (6,8,9),true,(8141/40000)⟩⟩, .regular ⟨.polynomial 41,[328, 350, 28, 332, 354, 7, 291],⟨areaIndex (2,5,6),true,(145237/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(145237/1000000)⟩, ⟨areaIndex (6,8,9),true,(8141/40000)⟩, ⟨areaIndex (1,7,8),true,(37031/200000)⟩,
   ⟨areaIndex (1,4,6),true,(135051/1000000)⟩, ⟨areaIndex (0,7,9),true,(17161/125000)⟩, ⟨areaIndex (0,2,8),true,(189049/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(212309/1000000)⟩, ⟨areaIndex (0,2,9),true,(97217/500000)⟩, ⟨areaIndex (2,3,6),true,(17093/100000)⟩,
   ⟨areaIndex (1,5,6),true,(39219/250000)⟩, ⟨areaIndex (3,5,8),true,(34211/250000)⟩, ⟨areaIndex (4,5,7),true,(162521/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[31, 313, 12, 351, 340, 333, 289],⟨areaIndex (2,4,6),true,(221641/1000000)⟩⟩, .regular ⟨.polynomial 43,[32, 38, 341, 28, 19, 318, 274],⟨areaIndex (0,2,7),true,(33757/100000)⟩⟩,
   .regular ⟨.polynomial 111,[35, 312, 84, 342, 34, 26, 290],⟨areaIndex (1,4,9),true,(252497/500000)⟩⟩, .regular ⟨.polynomial 101,[36, 13, 85, 341, 35, 317, 291],⟨areaIndex (1,5,8),true,(139289/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[85, 299, 329, 27, 63, 23, 276],⟨areaIndex (2,4,8),true,(199463/1000000)⟩⟩, .regular ⟨.polynomial 103,[30, 302, 317, 67, 323, 310, 195],⟨areaIndex (4,7,8),true,(97243/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[23, 357, 339],⟨areaIndex (0,1,2),true,(148357/500000)⟩⟩, .regular ⟨.polynomial 105,[39, 297, 282],⟨areaIndex (0,3,5),false,(819259/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[353, 12, 312],⟨areaIndex (0,3,9),true,(40411/125000)⟩⟩, .regular ⟨.polynomial 106,[350, 345, 3],⟨areaIndex (0,4,7),true,(283243/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[343, 338, 18],⟨areaIndex (1,2,3),true,(35693/100000)⟩⟩, .regular ⟨.polynomial 56,[344, 14, 10],⟨areaIndex (1,2,4),true,(112423/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(112423/250000)⟩, ⟨areaIndex (1,2,3),true,(35693/100000)⟩, ⟨areaIndex (0,4,7),true,(283243/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(40411/125000)⟩, ⟨areaIndex (0,3,5),false,(819259/1000000)⟩, ⟨areaIndex (0,1,2),true,(148357/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97243/1000000)⟩, ⟨areaIndex (2,4,8),true,(199463/1000000)⟩, ⟨areaIndex (1,5,8),true,(139289/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(252497/500000)⟩, ⟨areaIndex (0,2,7),true,(33757/100000)⟩, ⟨areaIndex (2,4,6),true,(221641/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[345, 21, 12],⟨areaIndex (1,2,5),true,(395113/1000000)⟩⟩, .regular ⟨.polynomial 58,[346, 337, 29],⟨areaIndex (1,2,7),true,(151679/500000)⟩⟩,
   .regular ⟨.polynomial 60,[341, 16, 319],⟨areaIndex (1,3,8),true,(74231/200000)⟩⟩, .regular ⟨.polynomial 62,[30, 332, 326],⟨areaIndex (2,3,4),true,(150667/500000)⟩⟩,
   .regular ⟨.polynomial 112,[31, 78, 321],⟨areaIndex (2,3,8),true,(11339/31250)⟩⟩, .regular ⟨.polynomial 66,[30, 321, 313],⟨areaIndex (3,5,9),true,(32627/100000)⟩⟩,
   .regular ⟨.polynomial 68,[29, 318, 314],⟨areaIndex (4,5,9),true,(348521/1000000)⟩⟩, .regular ⟨.polynomial 72,[3],⟨areaIndex (2,4,5),false,(349333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[313, 353, 371, 37, 18, 6],⟨areaIndex (2,6,7),true,(59693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[314, 354, 372, 38, 12, 35, 340],⟨areaIndex (3,6,9),true,(78059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[315, 355, 373, 39, 12, 28, 339],⟨areaIndex (4,6,7),true,(7533/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[316, 356, 374, 40, 361, 19, 337],⟨areaIndex (5,6,8),true,(50811/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(50811/500000)⟩, ⟨areaIndex (4,6,7),true,(7533/50000)⟩, ⟨areaIndex (3,6,9),true,(78059/500000)⟩,
   ⟨areaIndex (2,6,7),true,(59693/500000)⟩, ⟨areaIndex (2,4,5),false,(349333/500000)⟩, ⟨areaIndex (4,5,9),true,(348521/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(32627/100000)⟩, ⟨areaIndex (2,3,8),true,(11339/31250)⟩, ⟨areaIndex (2,3,4),true,(150667/500000)⟩,
   ⟨areaIndex (1,3,8),true,(74231/200000)⟩, ⟨areaIndex (1,2,7),true,(151679/500000)⟩, ⟨areaIndex (1,2,5),true,(395113/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[316, 351, 369, 70, 17, 312],⟨areaIndex (0,2,7),false,(124601/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[317, 352, 370, 71, 315, 17],⟨areaIndex (0,5,7),false,(330997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[317, 351, 367, 66, 24, 12, 343],⟨areaIndex (2,7,8),true,(78393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[314, 22, 368, 32, 319, 16, 303],⟨areaIndex (1,3,8),false,(616011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[314, 75, 369, 372, 19, 368],⟨areaIndex (0,8,9),true,(14821/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[315, 76, 370, 373, 22, 18, 17],⟨areaIndex (1,2,8),true,(163887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[316, 77, 371, 374, 381, 38, 29],⟨areaIndex (2,6,8),true,(24619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 328, 367, 369, 48, 40, 355],⟨areaIndex (1,6,8),true,(52231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[313, 40, 360, 365, 25, 64],⟨areaIndex (0,1,6),true,(55729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[314, 41, 361, 366, 358, 28, 80],⟨areaIndex (4,6,8),true,(112493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[314, 33, 37, 367, 309, 224, 346],⟨areaIndex (3,5,6),false,(841801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[187, 14, 359, 368, 212, 77],⟨areaIndex (5,6,7),false,(581271/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,6,7),false,(581271/1000000)⟩, ⟨areaIndex (3,5,6),false,(841801/1000000)⟩, ⟨areaIndex (4,6,8),true,(112493/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(55729/500000)⟩, ⟨areaIndex (1,6,8),true,(52231/500000)⟩, ⟨areaIndex (2,6,8),true,(24619/200000)⟩,
   ⟨areaIndex (1,2,8),true,(163887/500000)⟩, ⟨areaIndex (0,8,9),true,(14821/100000)⟩, ⟨areaIndex (1,3,8),false,(616011/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(78393/500000)⟩, ⟨areaIndex (0,5,7),false,(330997/500000)⟩, ⟨areaIndex (0,2,7),false,(124601/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[75, 5, 4, 369, 8, 74],⟨areaIndex (3,6,8),false,(274953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[312, 50, 82, 364, 26, 359],⟨areaIndex (2,3,7),true,(463/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[10, 343, 40, 365, 314, 363],⟨areaIndex (1,4,7),false,(445943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[310, 350, 356, 1, 32, 71, 70],⟨areaIndex (0,1,7),true,(175521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[311, 351, 357, 2, 27, 369, 366],⟨areaIndex (1,5,7),true,(425071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[312, 352, 358, 3, 11, 26, 366],⟨areaIndex (1,7,8),true,(3761/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[313, 353, 359, 4, 11, 62, 8],⟨areaIndex (6,7,8),true,(156337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[233, 53, 357, 26, 36, 75, 398],⟨areaIndex (0,1,8),true,(167901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[313, 344, 81, 361, 24, 312],⟨areaIndex (2,5,7),false,(289023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[314, 345, 82, 362, 363, 26],⟨areaIndex (4,5,7),true,(32507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 343, 19, 360, 325, 198],⟨areaIndex (1,2,8),false,(598031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[2, 344, 20, 361, 237, 198],⟨areaIndex (2,3,8),false,(661841/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(661841/1000000)⟩, ⟨areaIndex (1,2,8),false,(598031/1000000)⟩, ⟨areaIndex (4,5,7),true,(32507/200000)⟩,
   ⟨areaIndex (2,5,7),false,(289023/500000)⟩, ⟨areaIndex (0,1,8),true,(167901/1000000)⟩, ⟨areaIndex (6,7,8),true,(156337/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3761/20000)⟩, ⟨areaIndex (1,5,7),true,(425071/1000000)⟩, ⟨areaIndex (0,1,7),true,(175521/500000)⟩,
   ⟨areaIndex (1,4,7),false,(445943/1000000)⟩, ⟨areaIndex (2,3,7),true,(463/4000)⟩, ⟨areaIndex (3,6,8),false,(274953/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[315, 25, 355, 359, 367, 72, 361],⟨areaIndex (2,7,9),true,(134431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[14, 25, 69, 59, 368, 72, 362],⟨areaIndex (2,8,9),true,(105033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[13, 7, 355, 357, 359, 60],⟨areaIndex (3,5,7),true,(4391/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[15, 8, 348, 27, 363, 73, 362],⟨areaIndex (3,4,8),true,(131589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[316, 53, 347, 28, 361, 34],⟨areaIndex (3,5,8),true,(68837/500000)⟩⟩, .regular ⟨.polynomial 0,[20, 404, 386],⟨areaIndex (0,1,2),true,(148729/500000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 399, 381],⟨areaIndex (0,1,3),true,(268521/500000)⟩⟩, .regular ⟨.polynomial 75,[11, 396, 380],⟨areaIndex (0,1,4),true,(353901/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[400, 397, 4],⟨areaIndex (0,3,4),true,(317589/1000000)⟩⟩, .regular ⟨.polynomial 77,[401, 395, 4],⟨areaIndex (0,3,5),true,(161837/500000)⟩⟩,
   .regular ⟨.polynomial 80,[396, 29, 353],⟨areaIndex (0,5,9),true,(33421/100000)⟩⟩, .regular ⟨.polynomial 81,[392, 383, 38],⟨areaIndex (1,2,7),true,(152693/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(152693/500000)⟩, ⟨areaIndex (0,5,9),true,(33421/100000)⟩, ⟨areaIndex (0,3,5),true,(161837/500000)⟩,
   ⟨areaIndex (0,3,4),true,(317589/1000000)⟩, ⟨areaIndex (0,1,4),true,(353901/1000000)⟩, ⟨areaIndex (0,1,3),true,(268521/500000)⟩,
   ⟨areaIndex (0,1,2),true,(148729/500000)⟩, ⟨areaIndex (3,5,8),true,(68837/500000)⟩, ⟨areaIndex (3,4,8),true,(131589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4391/31250)⟩, ⟨areaIndex (2,8,9),true,(105033/500000)⟩, ⟨areaIndex (2,7,9),true,(134431/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 83,[387, 18, 365],⟨areaIndex (1,3,8),true,(7481/20000)⟩⟩, .regular ⟨.polynomial 84,[23, 378, 372],⟨areaIndex (2,3,4),true,(1207/4000)⟩⟩,
   .regular ⟨.polynomial 86,[379, 13, 362],⟨areaIndex (2,4,9),true,(320431/1000000)⟩⟩, .regular ⟨.polynomial 87,[377, 13, 358],⟨areaIndex (2,5,9),true,(198033/500000)⟩⟩,
   .regular ⟨.polynomial 88,[13, 368, 360],⟨areaIndex (3,5,9),true,(20407/62500)⟩⟩, .regular ⟨.polynomial 89,[372, 370, 22],⟨areaIndex (3,6,8),true,(342337/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 366, 362],⟨areaIndex (4,5,9),true,(69707/200000)⟩⟩, .regular ⟨.polynomial 8,[13, 407, 11, 74, 354],⟨areaIndex (0,1,9),true,(322701/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[14, 396, 13, 401, 349],⟨areaIndex (0,1,6),true,(113367/1000000)⟩⟩, .regular ⟨.polynomial 17,[420, 9, 67, 402, 362],⟨areaIndex (2,6,7),true,(29941/250000)⟩⟩,
   .regular ⟨.polynomial 19,[59, 19, 397, 392, 345],⟨areaIndex (2,3,7),true,(115837/1000000)⟩⟩, .regular ⟨.polynomial 92,[60, 374, 10, 390, 23],⟨areaIndex (1,3,9),true,(12689/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(12689/62500)⟩, ⟨areaIndex (2,3,7),true,(115837/1000000)⟩, ⟨areaIndex (2,6,7),true,(29941/250000)⟩,
   ⟨areaIndex (0,1,6),true,(113367/1000000)⟩, ⟨areaIndex (0,1,9),true,(322701/1000000)⟩, ⟨areaIndex (4,5,9),true,(69707/200000)⟩,
   ⟨areaIndex (3,6,8),true,(342337/1000000)⟩, ⟨areaIndex (3,5,9),true,(20407/62500)⟩, ⟨areaIndex (2,5,9),true,(198033/500000)⟩,
   ⟨areaIndex (2,4,9),true,(320431/1000000)⟩, ⟨areaIndex (2,3,4),true,(1207/4000)⟩, ⟨areaIndex (1,3,8),true,(7481/20000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 93,[381, 377, 19, 379, 35],⟨areaIndex (3,5,7),true,(35163/250000)⟩⟩, .regular ⟨.polynomial 22,[391, 373, 390, 6, 342],⟨areaIndex (4,5,7),true,(81269/500000)⟩⟩,
   .regular ⟨.polynomial 25,[383, 369, 9, 50, 338],⟨areaIndex (3,5,8),true,(34427/250000)⟩⟩, .regular ⟨.polynomial 27,[408, 384, 403, 75, 126],⟨areaIndex (1,5,6),true,(156997/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[409, 385, 404, 76, 263],⟨areaIndex (2,3,6),true,(171061/1000000)⟩⟩, .regular ⟨.polynomial 95,[9, 14, 417, 407, 350],⟨areaIndex (0,2,9),true,(198471/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[66, 423, 395, 23, 18, 21, 366],⟨areaIndex (1,4,7),true,(216253/1000000)⟩⟩, .regular ⟨.polynomial 109,[67, 415, 396, 35, 19, 420, 40],⟨areaIndex (0,2,8),true,(48121/250000)⟩⟩,
   .regular ⟨.polynomial 96,[419, 8, 376, 25, 21, 407, 355],⟨areaIndex (0,7,9),true,(139041/1000000)⟩⟩, .regular ⟨.polynomial 34,[217, 405, 398, 12, 71, 414, 56],⟨areaIndex (1,4,6),true,(33953/250000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 38, 422, 52, 4, 407, 369],⟨areaIndex (1,8,9),true,(351411/1000000)⟩⟩, .regular ⟨.polynomial 99,[410, 78, 388, 71, 22, 400, 354],⟨areaIndex (1,7,8),true,(23701/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(23701/125000)⟩, ⟨areaIndex (1,8,9),true,(351411/1000000)⟩, ⟨areaIndex (1,4,6),true,(33953/250000)⟩,
   ⟨areaIndex (0,7,9),true,(139041/1000000)⟩, ⟨areaIndex (0,2,8),true,(48121/250000)⟩, ⟨areaIndex (1,4,7),true,(216253/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(198471/1000000)⟩, ⟨areaIndex (2,3,6),true,(171061/1000000)⟩, ⟨areaIndex (1,5,6),true,(156997/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34427/250000)⟩, ⟨areaIndex (4,5,7),true,(81269/500000)⟩, ⟨areaIndex (3,5,7),true,(35163/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 110,[18, 20, 387, 84, 62, 398, 274],⟨areaIndex (6,8,9),true,(105087/500000)⟩⟩, .regular ⟨.polynomial 41,[414, 436, 27, 418, 440, 8, 377],⟨areaIndex (2,5,6),true,(2272/15625)⟩⟩,
   .regular ⟨.polynomial 42,[30, 399, 83, 437, 426, 419, 375],⟨areaIndex (2,4,6),true,(112183/500000)⟩⟩, .regular ⟨.polynomial 43,[31, 38, 427, 27, 19, 404, 360],⟨areaIndex (0,2,7),true,(85537/250000)⟩⟩,
   .regular ⟨.polynomial 111,[34, 398, 77, 428, 33, 25, 376],⟨areaIndex (1,4,9),true,(10253/20000)⟩⟩, .regular ⟨.polynomial 47,[35, 386, 29, 427, 49, 403, 64],⟨areaIndex (1,5,8),true,(17799/125000)⟩⟩,
   .regular ⟨.polynomial 102,[78, 385, 415, 26, 60, 23, 362],⟨areaIndex (2,4,8),true,(101923/500000)⟩⟩, .regular ⟨.polynomial 103,[29, 388, 403, 64, 409, 396, 281],⟨areaIndex (4,7,8),true,(97631/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[23, 443, 425],⟨areaIndex (0,1,2),true,(299367/1000000)⟩⟩, .regular ⟨.polynomial 105,[38, 383, 368],⟨areaIndex (0,3,5),false,(16119/20000)⟩⟩,
   .regular ⟨.polynomial 54,[439, 13, 398],⟨areaIndex (0,3,9),true,(325041/1000000)⟩⟩, .regular ⟨.polynomial 106,[436, 431, 3],⟨areaIndex (0,4,7),true,(283631/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(283631/1000000)⟩, ⟨areaIndex (0,3,9),true,(325041/1000000)⟩, ⟨areaIndex (0,3,5),false,(16119/20000)⟩,
   ⟨areaIndex (0,1,2),true,(299367/1000000)⟩, ⟨areaIndex (4,7,8),true,(97631/1000000)⟩, ⟨areaIndex (2,4,8),true,(101923/500000)⟩,
   ⟨areaIndex (1,5,8),true,(17799/125000)⟩, ⟨areaIndex (1,4,9),true,(10253/20000)⟩, ⟨areaIndex (0,2,7),true,(85537/250000)⟩,
   ⟨areaIndex (2,4,6),true,(112183/500000)⟩, ⟨areaIndex (2,5,6),true,(2272/15625)⟩, ⟨areaIndex (6,8,9),true,(105087/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[429, 424, 19],⟨areaIndex (1,2,3),true,(357061/1000000)⟩⟩, .regular ⟨.polynomial 56,[430, 15, 10],⟨areaIndex (1,2,4),true,(226589/500000)⟩⟩,
   .regular ⟨.polynomial 58,[431, 422, 28],⟨areaIndex (1,2,7),true,(76441/250000)⟩⟩, .regular ⟨.polynomial 59,[426, 20, 410],⟨areaIndex (1,3,4),true,(402253/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[427, 16, 405],⟨areaIndex (1,3,8),true,(46951/125000)⟩⟩, .regular ⟨.polynomial 113,[11, 18, 396],⟨areaIndex (1,5,9),true,(586803/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[31, 419, 413],⟨areaIndex (2,3,4),true,(301837/1000000)⟩⟩, .regular ⟨.polynomial 112,[32, 76, 408],⟨areaIndex (2,3,8),true,(365623/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[31, 408, 400],⟨areaIndex (3,5,9),true,(81663/250000)⟩⟩, .regular ⟨.polynomial 68,[31, 405, 401],⟨areaIndex (4,5,9),true,(174269/500000)⟩⟩,
   .regular ⟨.polynomial 72,[3],⟨areaIndex (2,4,5),false,(698163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[400, 440, 458, 38, 19, 8],⟨areaIndex (2,6,7),true,(120687/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(120687/1000000)⟩, ⟨areaIndex (2,4,5),false,(698163/1000000)⟩, ⟨areaIndex (4,5,9),true,(174269/500000)⟩,
   ⟨areaIndex (3,5,9),true,(81663/250000)⟩, ⟨areaIndex (2,3,8),true,(365623/1000000)⟩, ⟨areaIndex (2,3,4),true,(301837/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(586803/1000000)⟩, ⟨areaIndex (1,3,8),true,(46951/125000)⟩, ⟨areaIndex (1,3,4),true,(402253/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(76441/250000)⟩, ⟨areaIndex (1,2,4),true,(226589/500000)⟩, ⟨areaIndex (1,2,3),true,(357061/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[401, 441, 459, 39, 13, 36, 427],⟨areaIndex (3,6,9),true,(156717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[402, 442, 460, 40, 13, 30, 426],⟨areaIndex (4,6,7),true,(151467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[403, 443, 461, 41, 448, 20, 424],⟨areaIndex (5,6,8),true,(511/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[403, 438, 456, 71, 18, 399],⟨areaIndex (0,2,7),false,(15567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[404, 439, 457, 72, 402, 18],⟨areaIndex (0,5,7),false,(651941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[404, 438, 454, 69, 25, 14, 430],⟨areaIndex (2,7,8),true,(31553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[401, 23, 455, 34, 406, 17, 390],⟨areaIndex (1,3,8),false,(615589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[401, 63, 456, 459, 20, 455],⟨areaIndex (0,8,9),true,(29693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[402, 64, 457, 460, 23, 19, 18],⟨areaIndex (1,2,8),true,(330181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[403, 65, 458, 461, 468, 40, 30],⟨areaIndex (2,6,8),true,(123511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 415, 454, 456, 49, 42, 442],⟨areaIndex (1,6,8),true,(52517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[400, 42, 447, 452, 26, 64],⟨areaIndex (0,1,6),true,(56813/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(56813/500000)⟩, ⟨areaIndex (1,6,8),true,(52517/500000)⟩, ⟨areaIndex (2,6,8),true,(123511/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(330181/1000000)⟩, ⟨areaIndex (0,8,9),true,(29693/200000)⟩, ⟨areaIndex (1,3,8),false,(615589/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(31553/200000)⟩, ⟨areaIndex (0,5,7),false,(651941/1000000)⟩, ⟨areaIndex (0,2,7),false,(15567/25000)⟩,
   ⟨areaIndex (5,6,8),true,(511/5000)⟩, ⟨areaIndex (4,6,7),true,(151467/1000000)⟩, ⟨areaIndex (3,6,9),true,(156717/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[401, 43, 448, 453, 445, 29, 68],⟨areaIndex (4,6,8),true,(1133/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[401, 34, 39, 454, 396, 311, 433],⟨areaIndex (3,5,6),false,(841717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[75, 4, 3, 455, 7, 74],⟨areaIndex (3,6,8),false,(274683/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[398, 50, 82, 450, 26, 445],⟨areaIndex (2,3,7),true,(57953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[9, 429, 40, 451, 400, 449],⟨areaIndex (1,4,7),false,(445797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[302, 422, 41, 35, 25, 437, 436],⟨areaIndex (3,4,8),true,(8253/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[397, 437, 443, 2, 33, 71, 70],⟨areaIndex (0,1,7),true,(89001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[398, 438, 444, 3, 9, 61, 6],⟨areaIndex (6,7,8),true,(78817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[318, 53, 442, 24, 35, 73, 483],⟨areaIndex (0,1,8),true,(84931/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[398, 429, 80, 446, 22, 397],⟨areaIndex (2,5,7),false,(577853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 427, 16, 444, 409, 282],⟨areaIndex (1,2,8),false,(597979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 428, 17, 445, 321, 282],⟨areaIndex (2,3,8),false,(661759/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(661759/1000000)⟩, ⟨areaIndex (1,2,8),false,(597979/1000000)⟩, ⟨areaIndex (2,5,7),false,(577853/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(84931/500000)⟩, ⟨areaIndex (6,7,8),true,(78817/500000)⟩, ⟨areaIndex (0,1,7),true,(89001/250000)⟩,
   ⟨areaIndex (3,4,8),true,(8253/62500)⟩, ⟨areaIndex (1,4,7),false,(445797/1000000)⟩, ⟨areaIndex (2,3,7),true,(57953/500000)⟩,
   ⟨areaIndex (3,6,8),false,(274683/500000)⟩, ⟨areaIndex (3,5,6),false,(841717/1000000)⟩, ⟨areaIndex (4,6,8),true,(1133/10000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[400, 427, 82, 446, 450, 26],⟨areaIndex (4,5,8),true,(26989/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[400, 23, 440, 444, 452, 70, 446],⟨areaIndex (2,7,9),true,(26921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[12, 23, 68, 59, 453, 70, 447],⟨areaIndex (2,8,9),true,(10813/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[12, 7, 440, 442, 444, 60],⟨areaIndex (3,5,7),true,(35199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[400, 51, 431, 25, 445, 31],⟨areaIndex (3,5,8),true,(27599/200000)⟩⟩, .regular ⟨.polynomial 0,[17, 488, 470],⟨areaIndex (0,1,2),true,(149813/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 483, 465],⟨areaIndex (0,1,3),true,(135501/250000)⟩⟩, .regular ⟨.polynomial 75,[10, 480, 464],⟨areaIndex (0,1,4),true,(177931/500000)⟩⟩,
   .regular ⟨.polynomial 76,[484, 481, 14],⟨areaIndex (0,3,4),true,(9939/31250)⟩⟩, .regular ⟨.polynomial 80,[479, 25, 436],⟨areaIndex (0,5,9),true,(66893/200000)⟩⟩,
   .regular ⟨.polynomial 81,[475, 466, 34],⟨areaIndex (1,2,7),true,(306687/1000000)⟩⟩, .regular ⟨.polynomial 84,[19, 460, 454],⟨areaIndex (2,3,4),true,(150953/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(150953/500000)⟩, ⟨areaIndex (1,2,7),true,(306687/1000000)⟩, ⟨areaIndex (0,5,9),true,(66893/200000)⟩,
   ⟨areaIndex (0,3,4),true,(9939/31250)⟩, ⟨areaIndex (0,1,4),true,(177931/500000)⟩, ⟨areaIndex (0,1,3),true,(135501/250000)⟩,
   ⟨areaIndex (0,1,2),true,(149813/500000)⟩, ⟨areaIndex (3,5,8),true,(27599/200000)⟩, ⟨areaIndex (3,5,7),true,(35199/250000)⟩,
   ⟨areaIndex (2,8,9),true,(10813/50000)⟩, ⟨areaIndex (2,7,9),true,(26921/200000)⟩, ⟨areaIndex (4,5,8),true,(26989/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 86,[461, 10, 444],⟨areaIndex (2,4,9),true,(64121/200000)⟩⟩, .regular ⟨.polynomial 87,[459, 10, 440],⟨areaIndex (2,5,9),true,(20113/50000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 450, 442],⟨areaIndex (3,5,9),true,(81699/250000)⟩⟩, .regular ⟨.polynomial 89,[454, 452, 19],⟨areaIndex (3,6,8),true,(171817/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 488, 8, 70, 435],⟨areaIndex (0,1,9),true,(326597/1000000)⟩⟩, .regular ⟨.polynomial 91,[11, 477, 10, 482, 430],⟨areaIndex (0,1,6),true,(22867/200000)⟩⟩,
   .regular ⟨.polynomial 17,[501, 7, 62, 483, 443],⟨areaIndex (2,6,7),true,(120859/1000000)⟩⟩, .regular ⟨.polynomial 19,[54, 15, 478, 473, 426],⟨areaIndex (2,3,7),true,(57979/500000)⟩⟩,
   .regular ⟨.polynomial 92,[55, 455, 51, 471, 20],⟨areaIndex (1,3,9),true,(50831/250000)⟩⟩, .regular ⟨.polynomial 93,[462, 458, 16, 460, 30],⟨areaIndex (3,5,7),true,(28169/200000)⟩⟩,
   .regular ⟨.polynomial 25,[463, 449, 7, 43, 418],⟨areaIndex (3,5,8),true,(27603/200000)⟩⟩, .regular ⟨.polynomial 27,[488, 464, 483, 69, 206],⟨areaIndex (1,5,6),true,(157029/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(157029/1000000)⟩, ⟨areaIndex (3,5,8),true,(27603/200000)⟩, ⟨areaIndex (3,5,7),true,(28169/200000)⟩,
   ⟨areaIndex (1,3,9),true,(50831/250000)⟩, ⟨areaIndex (2,3,7),true,(57979/500000)⟩, ⟨areaIndex (2,6,7),true,(120859/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(22867/200000)⟩, ⟨areaIndex (0,1,9),true,(326597/1000000)⟩, ⟨areaIndex (3,6,8),true,(171817/500000)⟩,
   ⟨areaIndex (3,5,9),true,(81699/250000)⟩, ⟨areaIndex (2,5,9),true,(20113/50000)⟩, ⟨areaIndex (2,4,9),true,(64121/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 27,[489, 465, 484, 70, 343],⟨areaIndex (2,3,6),true,(21387/125000)⟩⟩, .regular ⟨.polynomial 95,[8, 12, 497, 487, 430],⟨areaIndex (0,2,9),true,(200013/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[60, 503, 475, 19, 15, 17, 446],⟨areaIndex (1,4,7),true,(54447/250000)⟩⟩, .regular ⟨.polynomial 109,[61, 495, 476, 30, 16, 500, 34],⟨areaIndex (0,2,8),true,(38791/200000)⟩⟩,
   .regular ⟨.polynomial 96,[499, 7, 456, 21, 18, 487, 435],⟨areaIndex (0,7,9),true,(4363/31250)⟩⟩, .regular ⟨.polynomial 34,[297, 485, 478, 11, 65, 494, 49],⟨areaIndex (1,4,6),true,(27217/200000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 33, 502, 45, 4, 487, 449],⟨areaIndex (1,8,9),true,(354309/1000000)⟩⟩, .regular ⟨.polynomial 99,[490, 72, 468, 65, 62, 480, 434],⟨areaIndex (1,7,8),true,(38271/200000)⟩⟩,
   .regular ⟨.polynomial 110,[16, 18, 467, 78, 55, 478, 354],⟨areaIndex (6,8,9),true,(213201/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 478, 76, 516, 505, 498, 454],⟨areaIndex (2,4,6),true,(56439/250000)⟩⟩,
   .regular ⟨.polynomial 114,[521, 479, 64, 517, 24, 499, 455],⟨areaIndex (2,5,6),true,(9159/62500)⟩⟩, .regular ⟨.polynomial 43,[27, 33, 507, 24, 18, 484, 440],⟨areaIndex (0,2,7),true,(344027/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(344027/1000000)⟩, ⟨areaIndex (2,5,6),true,(9159/62500)⟩, ⟨areaIndex (2,4,6),true,(56439/250000)⟩,
   ⟨areaIndex (6,8,9),true,(213201/1000000)⟩, ⟨areaIndex (1,7,8),true,(38271/200000)⟩, ⟨areaIndex (1,8,9),true,(354309/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(27217/200000)⟩, ⟨areaIndex (0,7,9),true,(4363/31250)⟩, ⟨areaIndex (0,2,8),true,(38791/200000)⟩,
   ⟨areaIndex (1,4,7),true,(54447/250000)⟩, ⟨areaIndex (0,2,9),true,(200013/1000000)⟩, ⟨areaIndex (2,3,6),true,(21387/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 111,[30, 478, 71, 508, 29, 23, 456],⟨areaIndex (1,4,9),true,(102983/200000)⟩⟩, .regular ⟨.polynomial 47,[31, 466, 26, 507, 42, 483, 57],⟨areaIndex (1,5,8),true,(71863/500000)⟩⟩,
   .regular ⟨.polynomial 102,[72, 465, 495, 24, 53, 64, 442],⟨areaIndex (2,4,8),true,(41137/200000)⟩⟩, .regular ⟨.polynomial 103,[27, 468, 483, 57, 489, 476, 361],⟨areaIndex (4,7,8),true,(24437/250000)⟩⟩,
   .regular ⟨.polynomial 104,[22, 523, 505],⟨areaIndex (0,1,2),true,(60067/200000)⟩⟩, .regular ⟨.polynomial 105,[34, 463, 448],⟨areaIndex (0,3,5),false,(200247/250000)⟩⟩,
   .regular ⟨.polynomial 54,[519, 13, 478],⟨areaIndex (0,3,9),true,(20351/62500)⟩⟩, .regular ⟨.polynomial 106,[516, 511, 3],⟨areaIndex (0,4,7),true,(70937/250000)⟩⟩,
   .regular ⟨.polynomial 55,[509, 504, 19],⟨areaIndex (1,2,3),true,(44637/125000)⟩⟩, .regular ⟨.polynomial 56,[510, 15, 11],⟨areaIndex (1,2,4),true,(454841/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[511, 502, 27],⟨areaIndex (1,2,7),true,(306859/1000000)⟩⟩, .regular ⟨.polynomial 59,[506, 20, 490],⟨areaIndex (1,3,4),true,(100947/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(100947/250000)⟩, ⟨areaIndex (1,2,7),true,(306859/1000000)⟩, ⟨areaIndex (1,2,4),true,(454841/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(44637/125000)⟩, ⟨areaIndex (0,4,7),true,(70937/250000)⟩, ⟨areaIndex (0,3,9),true,(20351/62500)⟩,
   ⟨areaIndex (0,3,5),false,(200247/250000)⟩, ⟨areaIndex (0,1,2),true,(60067/200000)⟩, ⟨areaIndex (4,7,8),true,(24437/250000)⟩,
   ⟨areaIndex (2,4,8),true,(41137/200000)⟩, ⟨areaIndex (1,5,8),true,(71863/500000)⟩, ⟨areaIndex (1,4,9),true,(102983/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[507, 16, 485],⟨areaIndex (1,3,8),true,(75471/200000)⟩⟩, .regular ⟨.polynomial 61,[11, 17, 478],⟨areaIndex (1,5,7),true,(428081/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[12, 19, 477],⟨areaIndex (1,5,9),true,(118207/200000)⟩⟩, .regular ⟨.polynomial 62,[31, 500, 494],⟨areaIndex (2,3,4),true,(150979/500000)⟩⟩,
   .regular ⟨.polynomial 112,[32, 70, 489],⟨areaIndex (2,3,8),true,(366723/1000000)⟩⟩, .regular ⟨.polynomial 66,[31, 489, 481],⟨areaIndex (3,5,9),true,(65369/200000)⟩⟩,
   .regular ⟨.polynomial 72,[2],⟨areaIndex (2,4,5),false,(349021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[480, 520, 538, 37, 19, 8],⟨areaIndex (2,6,7),true,(121241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[481, 521, 539, 38, 13, 35, 507],⟨areaIndex (3,6,9),true,(1961/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[482, 522, 540, 39, 13, 30, 506],⟨areaIndex (4,6,7),true,(6071/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[483, 523, 541, 40, 528, 20, 504],⟨areaIndex (5,6,8),true,(6403/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[483, 518, 536, 64, 18, 479],⟨areaIndex (0,2,7),false,(311281/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(311281/500000)⟩, ⟨areaIndex (5,6,8),true,(6403/62500)⟩, ⟨areaIndex (4,6,7),true,(6071/40000)⟩,
   ⟨areaIndex (3,6,9),true,(1961/12500)⟩, ⟨areaIndex (2,6,7),true,(121241/1000000)⟩, ⟨areaIndex (2,4,5),false,(349021/500000)⟩,
   ⟨areaIndex (3,5,9),true,(65369/200000)⟩, ⟨areaIndex (2,3,8),true,(366723/1000000)⟩, ⟨areaIndex (2,3,4),true,(150979/500000)⟩,
   ⟨areaIndex (1,5,9),true,(118207/200000)⟩, ⟨areaIndex (1,5,7),true,(428081/1000000)⟩, ⟨areaIndex (1,3,8),true,(75471/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[484, 519, 537, 65, 482, 18],⟨areaIndex (0,5,7),false,(648193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[484, 518, 534, 64, 25, 14, 510],⟨areaIndex (2,7,8),true,(79091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[481, 23, 535, 34, 486, 17, 470],⟨areaIndex (1,3,8),false,(61541/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[481, 69, 536, 539, 20, 535],⟨areaIndex (0,8,9),true,(148549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[482, 70, 537, 540, 23, 19, 18],⟨areaIndex (1,2,8),true,(165557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[483, 71, 538, 541, 548, 40, 31],⟨areaIndex (2,6,8),true,(123719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 495, 534, 536, 48, 42, 522],⟨areaIndex (1,6,8),true,(105247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[480, 42, 527, 532, 26, 60],⟨areaIndex (0,1,6),true,(1788/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[481, 43, 528, 533, 525, 29, 74],⟨areaIndex (4,6,8),true,(113613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[481, 35, 39, 534, 476, 391, 513],⟨areaIndex (3,5,6),false,(841687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[71, 4, 3, 535, 7, 70],⟨areaIndex (3,6,8),false,(549251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[478, 49, 21, 530, 26, 525],⟨areaIndex (2,3,7),true,(115981/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(115981/1000000)⟩, ⟨areaIndex (3,6,8),false,(549251/1000000)⟩, ⟨areaIndex (3,5,6),false,(841687/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(113613/1000000)⟩, ⟨areaIndex (0,1,6),true,(1788/15625)⟩, ⟨areaIndex (1,6,8),true,(105247/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(123719/1000000)⟩, ⟨areaIndex (1,2,8),true,(165557/500000)⟩, ⟨areaIndex (0,8,9),true,(148549/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(61541/100000)⟩, ⟨areaIndex (2,7,8),true,(79091/500000)⟩, ⟨areaIndex (0,5,7),false,(648193/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[9, 509, 40, 531, 480, 529],⟨areaIndex (1,4,7),false,(89147/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[382, 502, 41, 35, 25, 517, 516],⟨areaIndex (3,4,8),true,(66121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[477, 517, 523, 2, 33, 67, 66],⟨areaIndex (0,1,7),true,(7159/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[478, 518, 524, 3, 9, 59, 6],⟨areaIndex (6,7,8),true,(15811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[398, 53, 522, 23, 35, 69, 563],⟨areaIndex (0,1,8),true,(42647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[478, 509, 75, 526, 22, 477],⟨areaIndex (2,5,7),false,(577809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 507, 16, 524, 489, 362],⟨areaIndex (1,2,8),false,(597967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 508, 17, 525, 401, 362],⟨areaIndex (2,3,8),false,(33087/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[479, 22, 519, 523, 531, 67, 525],⟨areaIndex (2,7,9),true,(33659/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[11, 22, 65, 58, 532, 67, 526],⟨areaIndex (2,8,9),true,(219261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 6, 519, 521, 523, 59],⟨areaIndex (3,5,7),true,(70439/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[479, 50, 510, 24, 524, 29],⟨areaIndex (3,5,8),true,(138137/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(138137/1000000)⟩, ⟨areaIndex (3,5,7),true,(70439/500000)⟩, ⟨areaIndex (2,8,9),true,(219261/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(33659/250000)⟩, ⟨areaIndex (2,3,8),false,(33087/50000)⟩, ⟨areaIndex (1,2,8),false,(597967/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(577809/1000000)⟩, ⟨areaIndex (0,1,8),true,(42647/250000)⟩, ⟨areaIndex (6,7,8),true,(15811/100000)⟩,
   ⟨areaIndex (0,1,7),true,(7159/20000)⟩, ⟨areaIndex (3,4,8),true,(66121/500000)⟩, ⟨areaIndex (1,4,7),false,(89147/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[16, 567, 549],⟨areaIndex (0,1,2),true,(18777/62500)⟩⟩, .regular ⟨.polynomial 1,[10, 562, 544],⟨areaIndex (0,1,3),true,(10879/20000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 559, 543],⟨areaIndex (0,1,4),true,(89147/250000)⟩⟩, .regular ⟨.polynomial 76,[563, 560, 13],⟨areaIndex (0,3,4),true,(159121/500000)⟩⟩,
   .regular ⟨.polynomial 80,[558, 24, 515],⟨areaIndex (0,5,9),true,(334549/1000000)⟩⟩, .regular ⟨.polynomial 81,[554, 545, 33],⟨areaIndex (1,2,7),true,(307241/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 539, 533],⟨areaIndex (2,3,4),true,(301981/1000000)⟩⟩, .regular ⟨.polynomial 86,[540, 10, 523],⟨areaIndex (2,4,9),true,(80159/250000)⟩⟩,
   .regular ⟨.polynomial 87,[538, 10, 519],⟨areaIndex (2,5,9),true,(405261/1000000)⟩⟩, .regular ⟨.polynomial 88,[10, 529, 521],⟨areaIndex (3,5,9),true,(163439/500000)⟩⟩,
   .regular ⟨.polynomial 89,[533, 531, 18],⟨areaIndex (3,6,8),true,(34411/100000)⟩⟩, .regular ⟨.polynomial 8,[10, 567, 8, 69, 514],⟨areaIndex (0,1,9),true,(164033/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(164033/500000)⟩, ⟨areaIndex (3,6,8),true,(34411/100000)⟩, ⟨areaIndex (3,5,9),true,(163439/500000)⟩,
   ⟨areaIndex (2,5,9),true,(405261/1000000)⟩, ⟨areaIndex (2,4,9),true,(80159/250000)⟩, ⟨areaIndex (2,3,4),true,(301981/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(307241/1000000)⟩, ⟨areaIndex (0,5,9),true,(334549/1000000)⟩, ⟨areaIndex (0,3,4),true,(159121/500000)⟩,
   ⟨areaIndex (0,1,4),true,(89147/250000)⟩, ⟨areaIndex (0,1,3),true,(10879/20000)⟩, ⟨areaIndex (0,1,2),true,(18777/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 91,[11, 556, 10, 561, 509],⟨areaIndex (0,1,6),true,(114709/1000000)⟩⟩, .regular ⟨.polynomial 17,[580, 7, 61, 562, 522],⟨areaIndex (2,6,7),true,(3791/31250)⟩⟩,
   .regular ⟨.polynomial 19,[53, 15, 557, 552, 505],⟨areaIndex (2,3,7),true,(115993/1000000)⟩⟩, .regular ⟨.polynomial 92,[54, 534, 50, 550, 19],⟨areaIndex (1,3,9),true,(20359/100000)⟩⟩,
   .regular ⟨.polynomial 93,[541, 537, 16, 539, 29],⟨areaIndex (3,5,7),true,(70449/500000)⟩⟩, .regular ⟨.polynomial 25,[542, 528, 7, 42, 497],⟨areaIndex (3,5,8),true,(138141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[567, 543, 562, 67, 285],⟨areaIndex (1,5,6),true,(78621/500000)⟩⟩, .regular ⟨.polynomial 27,[568, 544, 563, 68, 422],⟨areaIndex (2,3,6),true,(2677/15625)⟩⟩,
   .regular ⟨.polynomial 95,[8, 12, 576, 566, 509],⟨areaIndex (0,2,9),true,(100291/500000)⟩⟩, .regular ⟨.polynomial 31,[59, 582, 554, 19, 15, 17, 525],⟨areaIndex (1,4,7),true,(218443/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[60, 574, 555, 29, 16, 579, 33],⟨areaIndex (0,2,8),true,(48649/250000)⟩⟩, .regular ⟨.polynomial 96,[578, 7, 535, 21, 18, 566, 514],⟨areaIndex (0,7,9),true,(139881/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(139881/1000000)⟩, ⟨areaIndex (0,2,8),true,(48649/250000)⟩, ⟨areaIndex (1,4,7),true,(218443/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(100291/500000)⟩, ⟨areaIndex (2,3,6),true,(2677/15625)⟩, ⟨areaIndex (1,5,6),true,(78621/500000)⟩,
   ⟨areaIndex (3,5,8),true,(138141/1000000)⟩, ⟨areaIndex (3,5,7),true,(70449/500000)⟩, ⟨areaIndex (1,3,9),true,(20359/100000)⟩,
   ⟨areaIndex (2,3,7),true,(115993/1000000)⟩, ⟨areaIndex (2,6,7),true,(3791/31250)⟩, ⟨areaIndex (0,1,6),true,(114709/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 34,[376, 564, 557, 11, 64, 573, 48],⟨areaIndex (1,4,6),true,(27237/200000)⟩⟩, .regular ⟨.polynomial 36,[17, 32, 581, 44, 4, 566, 528],⟨areaIndex (1,8,9),true,(355409/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[569, 71, 547, 64, 61, 559, 513],⟨areaIndex (1,7,8),true,(24041/125000)⟩⟩, .regular ⟨.polynomial 110,[16, 18, 546, 76, 54, 557, 433],⟨areaIndex (6,8,9),true,(214917/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 557, 75, 595, 584, 577, 533],⟨areaIndex (2,4,6),true,(56547/250000)⟩⟩, .regular ⟨.polynomial 114,[600, 558, 62, 596, 24, 578, 534],⟨areaIndex (2,5,6),true,(4599/31250)⟩⟩,
   .regular ⟨.polynomial 43,[27, 33, 586, 24, 18, 563, 519],⟨areaIndex (0,2,7),true,(86193/250000)⟩⟩, .regular ⟨.polynomial 111,[30, 557, 70, 587, 29, 23, 535],⟨areaIndex (1,4,9),true,(257881/500000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 545, 26, 586, 41, 562, 56],⟨areaIndex (1,5,8),true,(144247/1000000)⟩⟩, .regular ⟨.polynomial 102,[71, 544, 574, 24, 52, 143, 521],⟨areaIndex (2,4,8),true,(206487/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[27, 547, 562, 56, 568, 555, 440],⟨areaIndex (4,7,8),true,(48899/500000)⟩⟩, .regular ⟨.polynomial 104,[22, 602, 584],⟨areaIndex (0,1,2),true,(300709/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(300709/1000000)⟩, ⟨areaIndex (4,7,8),true,(48899/500000)⟩, ⟨areaIndex (2,4,8),true,(206487/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(144247/1000000)⟩, ⟨areaIndex (1,4,9),true,(257881/500000)⟩, ⟨areaIndex (0,2,7),true,(86193/250000)⟩,
   ⟨areaIndex (2,5,6),true,(4599/31250)⟩, ⟨areaIndex (2,4,6),true,(56547/250000)⟩, ⟨areaIndex (6,8,9),true,(214917/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24041/125000)⟩, ⟨areaIndex (1,8,9),true,(355409/1000000)⟩, ⟨areaIndex (1,4,6),true,(27237/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 105,[34, 542, 527],⟨areaIndex (0,3,5),false,(399521/500000)⟩⟩, .regular ⟨.polynomial 54,[598, 13, 557],⟨areaIndex (0,3,9),true,(325881/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[595, 590, 3],⟨areaIndex (0,4,7),true,(141899/500000)⟩⟩, .regular ⟨.polynomial 55,[588, 583, 19],⟨areaIndex (1,2,3),true,(22333/62500)⟩⟩,
   .regular ⟨.polynomial 56,[589, 15, 11],⟨areaIndex (1,2,4),true,(455373/1000000)⟩⟩, .regular ⟨.polynomial 58,[590, 581, 27],⟨areaIndex (1,2,7),true,(19207/62500)⟩⟩,
   .regular ⟨.polynomial 59,[585, 20, 569],⟨areaIndex (1,3,4),true,(404443/1000000)⟩⟩, .regular ⟨.polynomial 60,[586, 16, 564],⟨areaIndex (1,3,8),true,(47291/125000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 17, 557],⟨areaIndex (1,5,7),true,(17183/40000)⟩⟩, .regular ⟨.polynomial 113,[12, 19, 556],⟨areaIndex (1,5,9),true,(37041/62500)⟩⟩,
   .regular ⟨.polynomial 62,[31, 579, 573],⟨areaIndex (2,3,4),true,(301993/1000000)⟩⟩, .regular ⟨.polynomial 112,[32, 69, 568],⟨areaIndex (2,3,8),true,(14687/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14687/40000)⟩, ⟨areaIndex (2,3,4),true,(301993/1000000)⟩, ⟨areaIndex (1,5,9),true,(37041/62500)⟩,
   ⟨areaIndex (1,5,7),true,(17183/40000)⟩, ⟨areaIndex (1,3,8),true,(47291/125000)⟩, ⟨areaIndex (1,3,4),true,(404443/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19207/62500)⟩, ⟨areaIndex (1,2,4),true,(455373/1000000)⟩, ⟨areaIndex (1,2,3),true,(22333/62500)⟩,
   ⟨areaIndex (0,4,7),true,(141899/500000)⟩, ⟨areaIndex (0,3,9),true,(325881/1000000)⟩, ⟨areaIndex (0,3,5),false,(399521/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 66,[31, 568, 560],⟨areaIndex (3,5,9),true,(163449/500000)⟩⟩, .regular ⟨.polynomial 72,[2],⟨areaIndex (2,4,5),false,(698007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[559, 599, 617, 37, 19, 8],⟨areaIndex (2,6,7),true,(15183/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[560, 600, 618, 38, 13, 35, 586],⟨areaIndex (3,6,9),true,(156979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[561, 601, 619, 39, 13, 30, 585],⟨areaIndex (4,6,7),true,(75953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[562, 602, 620, 40, 607, 20, 583],⟨areaIndex (5,6,8),true,(20509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[562, 597, 615, 63, 18, 558],⟨areaIndex (0,2,7),false,(155629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[563, 598, 616, 64, 561, 18],⟨areaIndex (0,5,7),false,(646723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[563, 597, 613, 63, 25, 14, 589],⟨areaIndex (2,7,8),true,(3167/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[560, 23, 614, 34, 565, 17, 549],⟨areaIndex (1,3,8),false,(615309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[560, 68, 615, 618, 20, 614],⟨areaIndex (0,8,9),true,(37147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[561, 69, 616, 619, 23, 19, 18],⟨areaIndex (1,2,8),true,(331491/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(331491/1000000)⟩, ⟨areaIndex (0,8,9),true,(37147/250000)⟩, ⟨areaIndex (1,3,8),false,(615309/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3167/20000)⟩, ⟨areaIndex (0,5,7),false,(646723/1000000)⟩, ⟨areaIndex (0,2,7),false,(155629/250000)⟩,
   ⟨areaIndex (5,6,8),true,(20509/200000)⟩, ⟨areaIndex (4,6,7),true,(75953/500000)⟩, ⟨areaIndex (3,6,9),true,(156979/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(15183/125000)⟩, ⟨areaIndex (2,4,5),false,(698007/1000000)⟩, ⟨areaIndex (3,5,9),true,(163449/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[562, 70, 617, 620, 627, 40, 31],⟨areaIndex (2,6,8),true,(15477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 574, 613, 615, 48, 42, 601],⟨areaIndex (1,6,8),true,(105359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[559, 42, 606, 611, 26, 60],⟨areaIndex (0,1,6),true,(114747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[560, 43, 607, 612, 604, 29, 73],⟨areaIndex (4,6,8),true,(28437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[560, 35, 39, 613, 555, 470, 592],⟨areaIndex (3,5,6),false,(210419/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[70, 4, 3, 614, 7, 69],⟨areaIndex (3,6,8),false,(68651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[557, 49, 21, 609, 26, 604],⟨areaIndex (2,3,7),true,(116033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[9, 588, 40, 610, 559, 608],⟨areaIndex (1,4,7),false,(4457/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[461, 581, 41, 35, 25, 596, 595],⟨areaIndex (3,4,8),true,(5293/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[556, 596, 602, 2, 33, 67, 66],⟨areaIndex (0,1,7),true,(358703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[557, 597, 603, 3, 9, 59, 6],⟨areaIndex (6,7,8),true,(158301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[477, 53, 601, 23, 35, 69, 642],⟨areaIndex (0,1,8),true,(170873/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(170873/1000000)⟩, ⟨areaIndex (6,7,8),true,(158301/1000000)⟩, ⟨areaIndex (0,1,7),true,(358703/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5293/40000)⟩, ⟨areaIndex (1,4,7),false,(4457/10000)⟩, ⟨areaIndex (2,3,7),true,(116033/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(68651/125000)⟩, ⟨areaIndex (3,5,6),false,(210419/250000)⟩, ⟨areaIndex (4,6,8),true,(28437/250000)⟩,
   ⟨areaIndex (0,1,6),true,(114747/1000000)⟩, ⟨areaIndex (1,6,8),true,(105359/1000000)⟩, ⟨areaIndex (2,6,8),true,(15477/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[557, 588, 75, 605, 22, 556],⟨areaIndex (2,5,7),false,(577797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 586, 16, 603, 568, 441],⟨areaIndex (1,2,8),false,(149491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 587, 17, 604, 480, 441],⟨areaIndex (2,3,8),false,(132347/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[558, 22, 598, 602, 610, 67, 604],⟨areaIndex (2,7,9),true,(67321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[11, 22, 65, 58, 611, 67, 605],⟨areaIndex (2,8,9),true,(27583/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 6, 598, 600, 602, 59],⟨areaIndex (3,5,7),true,(14091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[558, 50, 589, 24, 603, 29],⟨areaIndex (3,5,8),true,(138189/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 646, 628],⟨areaIndex (0,1,2),true,(300747/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 641, 623],⟨areaIndex (0,1,3),true,(544703/1000000)⟩⟩, .regular ⟨.polynomial 75,[9, 638, 622],⟨areaIndex (0,1,4),true,(356873/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[642, 639, 13],⟨areaIndex (0,3,4),true,(12733/40000)⟩⟩, .regular ⟨.polynomial 80,[637, 24, 594],⟨areaIndex (0,5,9),true,(83647/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(83647/250000)⟩, ⟨areaIndex (0,3,4),true,(12733/40000)⟩, ⟨areaIndex (0,1,4),true,(356873/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(544703/1000000)⟩, ⟨areaIndex (0,1,2),true,(300747/1000000)⟩, ⟨areaIndex (3,5,8),true,(138189/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(14091/100000)⟩, ⟨areaIndex (2,8,9),true,(27583/125000)⟩, ⟨areaIndex (2,7,9),true,(67321/500000)⟩,
   ⟨areaIndex (2,3,8),false,(132347/200000)⟩, ⟨areaIndex (1,2,8),false,(149491/250000)⟩, ⟨areaIndex (2,5,7),false,(577797/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 81,[633, 624, 33],⟨areaIndex (1,2,7),true,(38433/125000)⟩⟩, .regular ⟨.polynomial 84,[18, 618, 612],⟨areaIndex (2,3,4),true,(302033/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[619, 10, 602],⟨areaIndex (2,4,9),true,(160321/500000)⟩⟩, .regular ⟨.polynomial 87,[617, 10, 598],⟨areaIndex (2,5,9),true,(50833/125000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 608, 600],⟨areaIndex (3,5,9),true,(32691/100000)⟩⟩, .regular ⟨.polynomial 89,[612, 610, 18],⟨areaIndex (3,6,8),true,(344301/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 646, 8, 69, 593],⟨areaIndex (0,1,9),true,(328627/1000000)⟩⟩, .regular ⟨.polynomial 91,[11, 635, 10, 640, 588],⟨areaIndex (0,1,6),true,(57427/500000)⟩⟩,
   .regular ⟨.polynomial 17,[659, 7, 61, 641, 601],⟨areaIndex (2,6,7),true,(121493/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 15, 636, 631, 584],⟨areaIndex (2,3,7),true,(116037/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[54, 613, 50, 629, 19],⟨areaIndex (1,3,9),true,(101913/500000)⟩⟩, .regular ⟨.polynomial 93,[620, 616, 16, 618, 29],⟨areaIndex (3,5,7),true,(70459/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(70459/500000)⟩, ⟨areaIndex (1,3,9),true,(101913/500000)⟩, ⟨areaIndex (2,3,7),true,(116037/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(121493/1000000)⟩, ⟨areaIndex (0,1,6),true,(57427/500000)⟩, ⟨areaIndex (0,1,9),true,(328627/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(344301/1000000)⟩, ⟨areaIndex (3,5,9),true,(32691/100000)⟩, ⟨areaIndex (2,5,9),true,(50833/125000)⟩,
   ⟨areaIndex (2,4,9),true,(160321/500000)⟩, ⟨areaIndex (2,3,4),true,(302033/1000000)⟩, ⟨areaIndex (1,2,7),true,(38433/125000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 25,[621, 607, 7, 42, 576],⟨areaIndex (3,5,8),true,(138191/1000000)⟩⟩, .regular ⟨.polynomial 27,[646, 622, 641, 67, 364],⟨areaIndex (1,5,6),true,(157359/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[647, 623, 642, 68, 501],⟨areaIndex (2,3,6),true,(34291/200000)⟩⟩, .regular ⟨.polynomial 95,[8, 12, 655, 645, 588],⟨areaIndex (0,2,9),true,(50199/250000)⟩⟩,
   .regular ⟨.polynomial 31,[59, 661, 633, 19, 15, 17, 604],⟨areaIndex (1,4,7),true,(21869/100000)⟩⟩, .regular ⟨.polynomial 109,[60, 653, 634, 29, 16, 658, 33],⟨areaIndex (0,2,8),true,(48707/250000)⟩⟩,
   .regular ⟨.polynomial 96,[657, 7, 614, 21, 18, 645, 593],⟨areaIndex (0,7,9),true,(70011/500000)⟩⟩, .regular ⟨.polynomial 34,[455, 643, 636, 11, 64, 652, 48],⟨areaIndex (1,4,6),true,(4257/31250)⟩⟩,
   .regular ⟨.polynomial 36,[17, 32, 660, 44, 4, 645, 607],⟨areaIndex (1,8,9),true,(355847/1000000)⟩⟩, .regular ⟨.polynomial 99,[648, 71, 626, 64, 61, 638, 592],⟨areaIndex (1,7,8),true,(38551/200000)⟩⟩,
   .regular ⟨.polynomial 110,[16, 18, 625, 76, 54, 636, 512],⟨areaIndex (6,8,9),true,(215737/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 636, 75, 674, 663, 656, 612],⟨areaIndex (2,4,6),true,(14147/62500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(14147/62500)⟩, ⟨areaIndex (6,8,9),true,(215737/1000000)⟩, ⟨areaIndex (1,7,8),true,(38551/200000)⟩,
   ⟨areaIndex (1,8,9),true,(355847/1000000)⟩, ⟨areaIndex (1,4,6),true,(4257/31250)⟩, ⟨areaIndex (0,7,9),true,(70011/500000)⟩,
   ⟨areaIndex (0,2,8),true,(48707/250000)⟩, ⟨areaIndex (1,4,7),true,(21869/100000)⟩, ⟨areaIndex (0,2,9),true,(50199/250000)⟩,
   ⟨areaIndex (2,3,6),true,(34291/200000)⟩, ⟨areaIndex (1,5,6),true,(157359/1000000)⟩, ⟨areaIndex (3,5,8),true,(138191/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 114,[679, 637, 62, 675, 24, 657, 613],⟨areaIndex (2,5,6),true,(147407/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 33, 665, 24, 18, 642, 598],⟨areaIndex (0,2,7),true,(43133/125000)⟩⟩,
   .regular ⟨.polynomial 111,[30, 636, 70, 666, 29, 23, 614],⟨areaIndex (1,4,9),true,(516261/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 624, 26, 665, 41, 641, 56],⟨areaIndex (1,5,8),true,(2889/20000)⟩⟩,
   .regular ⟨.polynomial 102,[71, 623, 653, 24, 52, 222, 600],⟨areaIndex (2,4,8),true,(6463/31250)⟩⟩, .regular ⟨.polynomial 103,[27, 626, 641, 56, 647, 634, 519],⟨areaIndex (4,7,8),true,(97821/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[22, 681, 663],⟨areaIndex (0,1,2),true,(150427/500000)⟩⟩, .regular ⟨.polynomial 105,[34, 621, 606],⟨areaIndex (0,3,5),false,(798289/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[677, 13, 636],⟨areaIndex (0,3,9),true,(163011/500000)⟩⟩, .regular ⟨.polynomial 106,[674, 669, 3],⟨areaIndex (0,4,7),true,(283821/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[667, 662, 19],⟨areaIndex (1,2,3),true,(71491/200000)⟩⟩, .regular ⟨.polynomial 56,[668, 15, 11],⟨areaIndex (1,2,4),true,(56947/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(56947/125000)⟩, ⟨areaIndex (1,2,3),true,(71491/200000)⟩, ⟨areaIndex (0,4,7),true,(283821/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(163011/500000)⟩, ⟨areaIndex (0,3,5),false,(798289/1000000)⟩, ⟨areaIndex (0,1,2),true,(150427/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97821/1000000)⟩, ⟨areaIndex (2,4,8),true,(6463/31250)⟩, ⟨areaIndex (1,5,8),true,(2889/20000)⟩,
   ⟨areaIndex (1,4,9),true,(516261/1000000)⟩, ⟨areaIndex (0,2,7),true,(43133/125000)⟩, ⟨areaIndex (2,5,6),true,(147407/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 58,[669, 660, 27],⟨areaIndex (1,2,7),true,(307493/1000000)⟩⟩, .regular ⟨.polynomial 59,[664, 20, 648],⟨areaIndex (1,3,4),true,(40469/100000)⟩⟩,
   .regular ⟨.polynomial 60,[665, 16, 643],⟨areaIndex (1,3,8),true,(75751/200000)⟩⟩, .regular ⟨.polynomial 61,[11, 17, 636],⟨areaIndex (1,5,7),true,(86041/200000)⟩⟩,
   .regular ⟨.polynomial 113,[12, 19, 635],⟨areaIndex (1,5,9),true,(593297/1000000)⟩⟩, .regular ⟨.polynomial 62,[31, 658, 652],⟨areaIndex (2,3,4),true,(302037/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[32, 69, 647],⟨areaIndex (2,3,8),true,(367387/1000000)⟩⟩, .regular ⟨.polynomial 66,[31, 647, 639],⟨areaIndex (3,5,9),true,(163459/500000)⟩⟩,
   .regular ⟨.polynomial 72,[2],⟨areaIndex (2,4,5),false,(697963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[638, 678, 696, 37, 19, 8],⟨areaIndex (2,6,7),true,(121553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[639, 679, 697, 38, 13, 35, 665],⟨areaIndex (3,6,9),true,(157049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[640, 680, 698, 39, 13, 30, 664],⟨areaIndex (4,6,7),true,(151957/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(151957/1000000)⟩, ⟨areaIndex (3,6,9),true,(157049/1000000)⟩, ⟨areaIndex (2,6,7),true,(121553/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(697963/1000000)⟩, ⟨areaIndex (3,5,9),true,(163459/500000)⟩, ⟨areaIndex (2,3,8),true,(367387/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(302037/1000000)⟩, ⟨areaIndex (1,5,9),true,(593297/1000000)⟩, ⟨areaIndex (1,5,7),true,(86041/200000)⟩,
   ⟨areaIndex (1,3,8),true,(75751/200000)⟩, ⟨areaIndex (1,3,4),true,(40469/100000)⟩, ⟨areaIndex (1,2,7),true,(307493/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[641, 681, 699, 40, 686, 20, 662],⟨areaIndex (5,6,8),true,(102583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[641, 676, 694, 63, 18, 637],⟨areaIndex (0,2,7),false,(311249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[642, 677, 695, 64, 640, 18],⟨areaIndex (0,5,7),false,(129231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[642, 676, 692, 63, 25, 14, 668],⟨areaIndex (2,7,8),true,(158417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[639, 23, 693, 34, 644, 17, 628],⟨areaIndex (1,3,8),false,(615267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[639, 68, 694, 697, 20, 693],⟨areaIndex (0,8,9),true,(2322/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[640, 69, 695, 698, 23, 19, 18],⟨areaIndex (1,2,8),true,(165821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[641, 70, 696, 699, 706, 40, 31],⟨areaIndex (2,6,8),true,(61929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 653, 692, 694, 48, 42, 680],⟨areaIndex (1,6,8),true,(1647/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[638, 42, 685, 690, 26, 60],⟨areaIndex (0,1,6),true,(114869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[639, 43, 686, 691, 683, 29, 73],⟨areaIndex (4,6,8),true,(28451/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[639, 35, 39, 692, 634, 549, 671],⟨areaIndex (3,5,6),false,(105209/125000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(105209/125000)⟩, ⟨areaIndex (4,6,8),true,(28451/250000)⟩, ⟨areaIndex (0,1,6),true,(114869/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(1647/15625)⟩, ⟨areaIndex (2,6,8),true,(61929/500000)⟩, ⟨areaIndex (1,2,8),true,(165821/500000)⟩,
   ⟨areaIndex (0,8,9),true,(2322/15625)⟩, ⟨areaIndex (1,3,8),false,(615267/1000000)⟩, ⟨areaIndex (2,7,8),true,(158417/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(129231/200000)⟩, ⟨areaIndex (0,2,7),false,(311249/500000)⟩, ⟨areaIndex (5,6,8),true,(102583/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[70, 4, 3, 693, 7, 69],⟨areaIndex (3,6,8),false,(68649/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[636, 49, 21, 688, 26, 683],⟨areaIndex (2,3,7),true,(58029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[9, 667, 40, 689, 638, 687],⟨areaIndex (1,4,7),false,(89137/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[540, 660, 41, 35, 25, 675, 674],⟨areaIndex (3,4,8),true,(33089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[635, 675, 681, 2, 33, 67, 66],⟨areaIndex (0,1,7),true,(71799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[636, 676, 682, 3, 9, 59, 6],⟨areaIndex (6,7,8),true,(7919/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[556, 53, 680, 23, 35, 69, 721],⟨areaIndex (0,1,8),true,(21373/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[636, 667, 75, 684, 22, 635],⟨areaIndex (2,5,7),false,(115557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 665, 16, 682, 647, 520],⟨areaIndex (1,2,8),false,(597961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 666, 17, 683, 559, 520],⟨areaIndex (2,3,8),false,(66173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[637, 22, 677, 681, 689, 67, 683],⟨areaIndex (2,7,9),true,(134643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[11, 22, 65, 58, 690, 67, 684],⟨areaIndex (2,8,9),true,(221309/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(221309/1000000)⟩, ⟨areaIndex (2,7,9),true,(134643/1000000)⟩, ⟨areaIndex (2,3,8),false,(66173/100000)⟩,
   ⟨areaIndex (1,2,8),false,(597961/1000000)⟩, ⟨areaIndex (2,5,7),false,(115557/200000)⟩, ⟨areaIndex (0,1,8),true,(21373/125000)⟩,
   ⟨areaIndex (6,7,8),true,(7919/50000)⟩, ⟨areaIndex (0,1,7),true,(71799/200000)⟩, ⟨areaIndex (3,4,8),true,(33089/250000)⟩,
   ⟨areaIndex (1,4,7),false,(89137/200000)⟩, ⟨areaIndex (2,3,7),true,(58029/500000)⟩, ⟨areaIndex (3,6,8),false,(68649/125000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 6, 677, 679, 681, 59],⟨areaIndex (3,5,7),true,(70461/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[637, 50, 668, 24, 682, 29],⟨areaIndex (3,5,8),true,(138209/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 725, 707],⟨areaIndex (0,1,2),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 720, 702],⟨areaIndex (0,1,3),true,(108999/200000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 717, 701],⟨areaIndex (0,1,4),true,(44623/125000)⟩⟩, .regular ⟨.polynomial 76,[721, 718, 13],⟨areaIndex (0,3,4),true,(79589/250000)⟩⟩,
   .regular ⟨.polynomial 80,[716, 24, 673],⟨areaIndex (0,5,9),true,(20913/62500)⟩⟩, .regular ⟨.polynomial 81,[712, 703, 33],⟨areaIndex (1,2,7),true,(307553/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 697, 691],⟨areaIndex (2,3,4),true,(151029/500000)⟩⟩, .regular ⟨.polynomial 86,[698, 10, 681],⟨areaIndex (2,4,9),true,(320643/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[696, 10, 677],⟨areaIndex (2,5,9),true,(407309/1000000)⟩⟩, .regular ⟨.polynomial 88,[10, 687, 679],⟨areaIndex (3,5,9),true,(163461/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(163461/500000)⟩, ⟨areaIndex (2,5,9),true,(407309/1000000)⟩, ⟨areaIndex (2,4,9),true,(320643/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(151029/500000)⟩, ⟨areaIndex (1,2,7),true,(307553/1000000)⟩, ⟨areaIndex (0,5,9),true,(20913/62500)⟩,
   ⟨areaIndex (0,3,4),true,(79589/250000)⟩, ⟨areaIndex (0,1,4),true,(44623/125000)⟩, ⟨areaIndex (0,1,3),true,(108999/200000)⟩,
   ⟨areaIndex (0,1,2),true,(300869/1000000)⟩, ⟨areaIndex (3,5,8),true,(138209/1000000)⟩, ⟨areaIndex (3,5,7),true,(70461/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 89,[691, 689, 18],⟨areaIndex (3,6,8),true,(17219/50000)⟩⟩, .regular ⟨.polynomial 8,[10, 725, 8, 69, 672],⟨areaIndex (0,1,9),true,(164421/500000)⟩⟩,
   .regular ⟨.polynomial 91,[11, 714, 10, 719, 667],⟨areaIndex (0,1,6),true,(114911/1000000)⟩⟩, .regular ⟨.polynomial 17,[738, 7, 61, 720, 680],⟨areaIndex (2,6,7),true,(30391/250000)⟩⟩,
   .regular ⟨.polynomial 19,[53, 15, 715, 710, 663],⟨areaIndex (2,3,7),true,(5803/50000)⟩⟩, .regular ⟨.polynomial 92,[54, 692, 50, 708, 19],⟨areaIndex (1,3,9),true,(203941/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[699, 695, 16, 697, 29],⟨areaIndex (3,5,7),true,(70463/500000)⟩⟩, .regular ⟨.polynomial 25,[700, 686, 7, 42, 655],⟨areaIndex (3,5,8),true,(13821/100000)⟩⟩,
   .regular ⟨.polynomial 27,[725, 701, 720, 67, 443],⟨areaIndex (1,5,6),true,(157403/1000000)⟩⟩, .regular ⟨.polynomial 27,[726, 702, 721, 68, 580],⟨areaIndex (2,3,6),true,(10719/62500)⟩⟩,
   .regular ⟨.polynomial 95,[8, 12, 734, 724, 667],⟨areaIndex (0,2,9),true,(100439/500000)⟩⟩, .regular ⟨.polynomial 31,[59, 740, 712, 19, 15, 17, 683],⟨areaIndex (1,4,7),true,(109393/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(109393/500000)⟩, ⟨areaIndex (0,2,9),true,(100439/500000)⟩, ⟨areaIndex (2,3,6),true,(10719/62500)⟩,
   ⟨areaIndex (1,5,6),true,(157403/1000000)⟩, ⟨areaIndex (3,5,8),true,(13821/100000)⟩, ⟨areaIndex (3,5,7),true,(70463/500000)⟩,
   ⟨areaIndex (1,3,9),true,(203941/1000000)⟩, ⟨areaIndex (2,3,7),true,(5803/50000)⟩, ⟨areaIndex (2,6,7),true,(30391/250000)⟩,
   ⟨areaIndex (0,1,6),true,(114911/1000000)⟩, ⟨areaIndex (0,1,9),true,(164421/500000)⟩, ⟨areaIndex (3,6,8),true,(17219/50000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 109,[60, 732, 713, 29, 16, 737, 33],⟨areaIndex (0,2,8),true,(194919/1000000)⟩⟩, .regular ⟨.polynomial 96,[736, 7, 693, 21, 18, 724, 672],⟨areaIndex (0,7,9),true,(35021/250000)⟩⟩,
   .regular ⟨.polynomial 34,[534, 722, 715, 11, 64, 731, 48],⟨areaIndex (1,4,6),true,(1703/12500)⟩⟩, .regular ⟨.polynomial 36,[17, 32, 739, 44, 4, 724, 686],⟨areaIndex (1,8,9),true,(356021/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[727, 71, 705, 64, 61, 717, 671],⟨areaIndex (1,7,8),true,(192933/1000000)⟩⟩, .regular ⟨.polynomial 110,[16, 18, 704, 76, 54, 715, 591],⟨areaIndex (6,8,9),true,(108049/500000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 715, 75, 753, 742, 735, 691],⟨areaIndex (2,4,6),true,(5661/25000)⟩⟩, .regular ⟨.polynomial 114,[758, 716, 62, 754, 24, 736, 692],⟨areaIndex (2,5,6),true,(147503/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[27, 33, 744, 24, 18, 721, 677],⟨areaIndex (0,2,7),true,(345179/1000000)⟩⟩, .regular ⟨.polynomial 111,[30, 715, 70, 745, 29, 23, 693],⟨areaIndex (1,4,9),true,(516483/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 703, 26, 744, 41, 720, 56],⟨areaIndex (1,5,8),true,(14453/100000)⟩⟩, .regular ⟨.polynomial 102,[71, 702, 732, 24, 52, 301, 679],⟨areaIndex (2,4,8),true,(41391/200000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(41391/200000)⟩, ⟨areaIndex (1,5,8),true,(14453/100000)⟩, ⟨areaIndex (1,4,9),true,(516483/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(345179/1000000)⟩, ⟨areaIndex (2,5,6),true,(147503/1000000)⟩, ⟨areaIndex (2,4,6),true,(5661/25000)⟩,
   ⟨areaIndex (6,8,9),true,(108049/500000)⟩, ⟨areaIndex (1,7,8),true,(192933/1000000)⟩, ⟨areaIndex (1,8,9),true,(356021/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(1703/12500)⟩, ⟨areaIndex (0,7,9),true,(35021/250000)⟩, ⟨areaIndex (0,2,8),true,(194919/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 103,[27, 705, 720, 56, 726, 713, 598],⟨areaIndex (4,7,8),true,(9783/100000)⟩⟩, .regular ⟨.polynomial 104,[22, 760, 742],⟨areaIndex (0,1,2),true,(300911/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[34, 700, 685],⟨areaIndex (0,3,5),false,(797997/1000000)⟩⟩, .regular ⟨.polynomial 54,[756, 13, 715],⟨areaIndex (0,3,9),true,(81521/250000)⟩⟩,
   .regular ⟨.polynomial 106,[753, 748, 3],⟨areaIndex (0,4,7),true,(28383/100000)⟩⟩, .regular ⟨.polynomial 55,[746, 741, 19],⟨areaIndex (1,2,3),true,(5586/15625)⟩⟩,
   .regular ⟨.polynomial 56,[747, 15, 11],⟨areaIndex (1,2,4),true,(1424/3125)⟩⟩, .regular ⟨.polynomial 58,[748, 739, 27],⟨areaIndex (1,2,7),true,(76891/250000)⟩⟩,
   .regular ⟨.polynomial 59,[743, 20, 727],⟨areaIndex (1,3,4),true,(202393/500000)⟩⟩, .regular ⟨.polynomial 60,[744, 16, 722],⟨areaIndex (1,3,8),true,(378933/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 17, 715],⟨areaIndex (1,5,7),true,(430463/1000000)⟩⟩, .regular ⟨.polynomial 113,[12, 19, 714],⟨areaIndex (1,5,9),true,(593551/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(593551/1000000)⟩, ⟨areaIndex (1,5,7),true,(430463/1000000)⟩, ⟨areaIndex (1,3,8),true,(378933/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(202393/500000)⟩, ⟨areaIndex (1,2,7),true,(76891/250000)⟩, ⟨areaIndex (1,2,4),true,(1424/3125)⟩,
   ⟨areaIndex (1,2,3),true,(5586/15625)⟩, ⟨areaIndex (0,4,7),true,(28383/100000)⟩, ⟨areaIndex (0,3,9),true,(81521/250000)⟩,
   ⟨areaIndex (0,3,5),false,(797997/1000000)⟩, ⟨areaIndex (0,1,2),true,(300911/1000000)⟩, ⟨areaIndex (4,7,8),true,(9783/100000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 62,[31, 737, 731],⟨areaIndex (2,3,4),true,(15103/50000)⟩⟩, .regular ⟨.polynomial 112,[32, 69, 726],⟨areaIndex (2,3,8),true,(367477/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[31, 726, 718],⟨areaIndex (3,5,9),true,(163463/500000)⟩⟩, .regular ⟨.polynomial 72,[2],⟨areaIndex (2,4,5),false,(34897/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[717, 757, 775, 37, 19, 8],⟨areaIndex (2,6,7),true,(121587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[718, 758, 776, 38, 13, 35, 744],⟨areaIndex (3,6,9),true,(78541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[719, 759, 777, 39, 764, 19, 740],⟨areaIndex (5,6,8),true,(51299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[719, 754, 772, 62, 17, 715],⟨areaIndex (0,2,7),false,(622491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[720, 755, 773, 63, 718, 17],⟨areaIndex (0,5,7),false,(322967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[720, 754, 770, 62, 24, 13, 746],⟨areaIndex (2,7,8),true,(158443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[717, 22, 771, 33, 722, 16, 706],⟨areaIndex (1,3,8),false,(615251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[717, 67, 772, 775, 19, 771],⟨areaIndex (0,8,9),true,(148617/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(148617/1000000)⟩, ⟨areaIndex (1,3,8),false,(615251/1000000)⟩, ⟨areaIndex (2,7,8),true,(158443/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(322967/500000)⟩, ⟨areaIndex (0,2,7),false,(622491/1000000)⟩, ⟨areaIndex (5,6,8),true,(51299/500000)⟩,
   ⟨areaIndex (3,6,9),true,(78541/500000)⟩, ⟨areaIndex (2,6,7),true,(121587/1000000)⟩, ⟨areaIndex (2,4,5),false,(34897/50000)⟩,
   ⟨areaIndex (3,5,9),true,(163463/500000)⟩, ⟨areaIndex (2,3,8),true,(367477/1000000)⟩, ⟨areaIndex (2,3,4),true,(15103/50000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[718, 68, 773, 776, 22, 18, 17],⟨areaIndex (1,2,8),true,(41463/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[719, 69, 774, 777, 784, 39, 30],⟨areaIndex (2,6,8),true,(61939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 731, 770, 772, 47, 41, 758],⟨areaIndex (1,6,8),true,(105427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[716, 41, 763, 768, 25, 59],⟨areaIndex (0,1,6),true,(28729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[717, 42, 764, 769, 761, 28, 72],⟨areaIndex (4,6,8),true,(113827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[717, 34, 38, 770, 712, 627, 749],⟨areaIndex (3,5,6),false,(84167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[69, 4, 3, 771, 7, 68],⟨areaIndex (3,6,8),false,(8581/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[714, 48, 20, 766, 25, 761],⟨areaIndex (2,3,7),true,(29017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[9, 745, 39, 767, 716, 765],⟨areaIndex (1,4,7),false,(5571/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[618, 738, 40, 34, 24, 753, 752],⟨areaIndex (3,4,8),true,(8273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[713, 753, 759, 2, 32, 66, 65],⟨areaIndex (0,1,7),true,(35911/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[714, 754, 760, 3, 9, 58, 6],⟨areaIndex (6,7,8),true,(39603/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(39603/250000)⟩, ⟨areaIndex (0,1,7),true,(35911/100000)⟩, ⟨areaIndex (3,4,8),true,(8273/62500)⟩,
   ⟨areaIndex (1,4,7),false,(5571/12500)⟩, ⟨areaIndex (2,3,7),true,(29017/250000)⟩, ⟨areaIndex (3,6,8),false,(8581/15625)⟩,
   ⟨areaIndex (3,5,6),false,(84167/100000)⟩, ⟨areaIndex (4,6,8),true,(113827/1000000)⟩, ⟨areaIndex (0,1,6),true,(28729/250000)⟩,
   ⟨areaIndex (1,6,8),true,(105427/1000000)⟩, ⟨areaIndex (2,6,8),true,(61939/500000)⟩, ⟨areaIndex (1,2,8),true,(41463/125000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[634, 52, 758, 22, 34, 68, 799],⟨areaIndex (0,1,8),true,(171027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[714, 745, 74, 762, 21, 713],⟨areaIndex (2,5,7),false,(288889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 743, 16, 760, 725, 598],⟨areaIndex (1,2,8),false,(597959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 744, 17, 761, 637, 598],⟨areaIndex (2,3,8),false,(661727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[10, 21, 63, 56, 767, 65, 761],⟨areaIndex (2,8,9),true,(221603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[10, 5, 754, 756, 758, 57],⟨areaIndex (3,5,7),true,(2202/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[714, 48, 745, 23, 759, 27],⟨areaIndex (3,5,8),true,(138217/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 802, 784],⟨areaIndex (0,1,2),true,(75229/250000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 797, 779],⟨areaIndex (0,1,3),true,(54511/100000)⟩⟩, .regular ⟨.polynomial 75,[8, 794, 778],⟨areaIndex (0,1,4),true,(357027/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[798, 795, 12],⟨areaIndex (0,3,4),true,(9949/31250)⟩⟩, .regular ⟨.polynomial 80,[793, 23, 750],⟨areaIndex (0,5,9),true,(334617/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(334617/1000000)⟩, ⟨areaIndex (0,3,4),true,(9949/31250)⟩, ⟨areaIndex (0,1,4),true,(357027/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(54511/100000)⟩, ⟨areaIndex (0,1,2),true,(75229/250000)⟩, ⟨areaIndex (3,5,8),true,(138217/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2202/15625)⟩, ⟨areaIndex (2,8,9),true,(221603/1000000)⟩, ⟨areaIndex (2,3,8),false,(661727/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(597959/1000000)⟩, ⟨areaIndex (2,5,7),false,(288889/500000)⟩, ⟨areaIndex (0,1,8),true,(171027/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 81,[789, 780, 31],⟨areaIndex (1,2,7),true,(307587/1000000)⟩⟩, .regular ⟨.polynomial 84,[17, 774, 768],⟨areaIndex (2,3,4),true,(75517/250000)⟩⟩,
   .regular ⟨.polynomial 87,[772, 9, 753],⟨areaIndex (2,5,9),true,(407603/1000000)⟩⟩, .regular ⟨.polynomial 88,[9, 763, 755],⟨areaIndex (3,5,9),true,(20433/62500)⟩⟩,
   .regular ⟨.polynomial 89,[767, 765, 16],⟨areaIndex (3,6,8),true,(86103/250000)⟩⟩, .regular ⟨.polynomial 8,[9, 801, 7, 66, 748],⟨areaIndex (0,1,9),true,(13157/40000)⟩⟩,
   .regular ⟨.polynomial 91,[10, 790, 9, 795, 743],⟨areaIndex (0,1,6),true,(114933/1000000)⟩⟩, .regular ⟨.polynomial 17,[814, 6, 58, 796, 756],⟨areaIndex (2,6,7),true,(15199/125000)⟩⟩,
   .regular ⟨.polynomial 19,[50, 14, 791, 786, 739],⟨areaIndex (2,3,7),true,(116069/1000000)⟩⟩, .regular ⟨.polynomial 92,[51, 768, 47, 784, 17],⟨areaIndex (1,3,9),true,(50997/250000)⟩⟩,
   .regular ⟨.polynomial 93,[775, 771, 15, 773, 27],⟨areaIndex (3,5,7),true,(140929/1000000)⟩⟩, .regular ⟨.polynomial 25,[776, 762, 7, 40, 731],⟨areaIndex (3,5,8),true,(69109/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(69109/500000)⟩, ⟨areaIndex (3,5,7),true,(140929/1000000)⟩, ⟨areaIndex (1,3,9),true,(50997/250000)⟩,
   ⟨areaIndex (2,3,7),true,(116069/1000000)⟩, ⟨areaIndex (2,6,7),true,(15199/125000)⟩, ⟨areaIndex (0,1,6),true,(114933/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(13157/40000)⟩, ⟨areaIndex (3,6,8),true,(86103/250000)⟩, ⟨areaIndex (3,5,9),true,(20433/62500)⟩,
   ⟨areaIndex (2,5,9),true,(407603/1000000)⟩, ⟨areaIndex (2,3,4),true,(75517/250000)⟩, ⟨areaIndex (1,2,7),true,(307587/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 27,[801, 777, 796, 64, 519],⟨areaIndex (1,5,6),true,(157421/1000000)⟩⟩, .regular ⟨.polynomial 27,[802, 778, 797, 65, 656],⟨areaIndex (2,3,6),true,(171523/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[8, 88, 810, 800, 743],⟨areaIndex (0,2,9),true,(20091/100000)⟩⟩, .regular ⟨.polynomial 31,[56, 816, 788, 18, 14, 16, 759],⟨areaIndex (1,4,7),true,(109413/500000)⟩⟩,
   .regular ⟨.polynomial 109,[57, 808, 789, 27, 15, 813, 31],⟨areaIndex (0,2,8),true,(194959/1000000)⟩⟩, .regular ⟨.polynomial 96,[812, 7, 769, 20, 17, 800, 748],⟨areaIndex (0,7,9),true,(140109/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[610, 798, 791, 11, 61, 807, 46],⟨areaIndex (1,4,6),true,(68123/500000)⟩⟩, .regular ⟨.polynomial 36,[93, 30, 815, 42, 4, 800, 762],⟨areaIndex (1,8,9),true,(356091/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[803, 68, 781, 61, 58, 793, 747],⟨areaIndex (1,7,8),true,(193011/1000000)⟩⟩, .regular ⟨.polynomial 110,[16, 18, 780, 73, 51, 791, 667],⟨areaIndex (6,8,9),true,(216257/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 791, 72, 829, 818, 811, 767],⟨areaIndex (2,4,6),true,(113239/500000)⟩⟩, .regular ⟨.polynomial 114,[834, 792, 59, 830, 23, 812, 768],⟨areaIndex (2,5,6),true,(147541/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(147541/1000000)⟩, ⟨areaIndex (2,4,6),true,(113239/500000)⟩, ⟨areaIndex (6,8,9),true,(216257/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(193011/1000000)⟩, ⟨areaIndex (1,8,9),true,(356091/1000000)⟩, ⟨areaIndex (1,4,6),true,(68123/500000)⟩,
   ⟨areaIndex (0,7,9),true,(140109/1000000)⟩, ⟨areaIndex (0,2,8),true,(194959/1000000)⟩, ⟨areaIndex (1,4,7),true,(109413/500000)⟩,
   ⟨areaIndex (0,2,9),true,(20091/100000)⟩, ⟨areaIndex (2,3,6),true,(171523/1000000)⟩, ⟨areaIndex (1,5,6),true,(157421/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 43,[26, 109, 820, 23, 18, 797, 753],⟨areaIndex (0,2,7),true,(345223/1000000)⟩⟩, .regular ⟨.polynomial 111,[29, 791, 67, 821, 28, 99, 769],⟨areaIndex (1,4,9),true,(516569/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[30, 779, 25, 820, 39, 796, 54],⟨areaIndex (1,5,8),true,(144561/1000000)⟩⟩, .regular ⟨.polynomial 102,[68, 778, 808, 24, 50, 377, 755],⟨areaIndex (2,4,8),true,(207017/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[26, 781, 796, 54, 802, 789, 674],⟨areaIndex (4,7,8),true,(48917/500000)⟩⟩, .regular ⟨.polynomial 104,[22, 836, 818],⟨areaIndex (0,1,2),true,(300933/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[33, 776, 761],⟨areaIndex (0,3,5),false,(398941/500000)⟩⟩, .regular ⟨.polynomial 54,[832, 13, 791],⟨areaIndex (0,3,9),true,(326109/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[829, 824, 3],⟨areaIndex (0,4,7),true,(141917/500000)⟩⟩, .regular ⟨.polynomial 55,[822, 817, 19],⟨areaIndex (1,2,3),true,(357523/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[823, 15, 11],⟨areaIndex (1,2,4),true,(113931/250000)⟩⟩, .regular ⟨.polynomial 58,[824, 815, 27],⟨areaIndex (1,2,7),true,(38449/125000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(38449/125000)⟩, ⟨areaIndex (1,2,4),true,(113931/250000)⟩, ⟨areaIndex (1,2,3),true,(357523/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(141917/500000)⟩, ⟨areaIndex (0,3,9),true,(326109/1000000)⟩, ⟨areaIndex (0,3,5),false,(398941/500000)⟩,
   ⟨areaIndex (0,1,2),true,(300933/1000000)⟩, ⟨areaIndex (4,7,8),true,(48917/500000)⟩, ⟨areaIndex (2,4,8),true,(207017/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(144561/1000000)⟩, ⟨areaIndex (1,4,9),true,(516569/1000000)⟩, ⟨areaIndex (0,2,7),true,(345223/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 59,[819, 20, 803],⟨areaIndex (1,3,4),true,(202413/500000)⟩⟩, .regular ⟨.polynomial 61,[10, 16, 790],⟨areaIndex (1,5,7),true,(107643/250000)⟩⟩,
   .regular ⟨.polynomial 113,[11, 18, 789],⟨areaIndex (1,5,9),true,(148413/250000)⟩⟩, .regular ⟨.polynomial 112,[30, 65, 800],⟨areaIndex (2,3,8),true,(45939/125000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 800, 792],⟨areaIndex (3,5,9),true,(326929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[790, 830, 848, 34, 16, 5],⟨areaIndex (2,6,7),true,(121601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,9, true⟩,[791, 831, 849, 35, 10, 32, 817],⟨areaIndex (3,6,9),true,(31419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[792, 832, 850, 36, 837, 16, 813],⟨areaIndex (5,6,8),true,(25651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[792, 827, 845, 57, 14, 788],⟨areaIndex (0,2,7),false,(622489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[793, 828, 846, 58, 791, 14],⟨areaIndex (0,5,7),false,(645847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[793, 827, 843, 57, 21, 10, 819],⟨areaIndex (2,7,8),true,(158453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[790, 19, 844, 30, 795, 13, 779],⟨areaIndex (1,3,8),false,(153811/250000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(153811/250000)⟩, ⟨areaIndex (2,7,8),true,(158453/1000000)⟩, ⟨areaIndex (0,5,7),false,(645847/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(622489/1000000)⟩, ⟨areaIndex (5,6,8),true,(25651/250000)⟩, ⟨areaIndex (3,6,9),true,(31419/200000)⟩,
   ⟨areaIndex (2,6,7),true,(121601/1000000)⟩, ⟨areaIndex (3,5,9),true,(326929/1000000)⟩, ⟨areaIndex (2,3,8),true,(45939/125000)⟩,
   ⟨areaIndex (1,5,9),true,(148413/250000)⟩, ⟨areaIndex (1,5,7),true,(107643/250000)⟩, ⟨areaIndex (1,3,4),true,(202413/500000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,9, false⟩,[790, 62, 845, 848, 16, 844],⟨areaIndex (0,8,9),true,(148621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[791, 63, 846, 849, 19, 15, 14],⟨areaIndex (1,2,8),true,(331729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,6, true⟩,[792, 64, 847, 850, 857, 36, 27],⟨areaIndex (2,6,8),true,(61943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 804, 843, 845, 44, 38, 831],⟨areaIndex (1,6,8),true,(52717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[789, 38, 836, 841, 22, 55],⟨areaIndex (0,1,6),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[790, 39, 837, 842, 834, 25, 67],⟨areaIndex (4,6,8),true,(113837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[790, 31, 35, 843, 785, 700, 822],⟨areaIndex (3,5,6),false,(841669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[64, 4, 3, 844, 7, 63],⟨areaIndex (3,6,8),false,(549179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[787, 45, 18, 839, 22, 834],⟨areaIndex (2,3,7),true,(14509/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[690, 810, 36, 30, 20, 825, 824],⟨areaIndex (3,4,8),true,(132373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[785, 825, 831, 1, 28, 61, 60],⟨areaIndex (0,1,7),true,(179577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[786, 826, 832, 2, 8, 54, 5],⟨areaIndex (6,7,8),true,(79213/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(79213/500000)⟩, ⟨areaIndex (0,1,7),true,(179577/500000)⟩, ⟨areaIndex (3,4,8),true,(132373/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14509/125000)⟩, ⟨areaIndex (3,6,8),false,(549179/1000000)⟩, ⟨areaIndex (3,5,6),false,(841669/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(113837/1000000)⟩, ⟨areaIndex (0,1,6),true,(22987/200000)⟩, ⟨areaIndex (1,6,8),true,(52717/500000)⟩,
   ⟨areaIndex (2,6,8),true,(61943/500000)⟩, ⟨areaIndex (1,2,8),true,(331729/1000000)⟩, ⟨areaIndex (0,8,9),true,(148621/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[706, 48, 830, 20, 30, 63, 871],⟨areaIndex (0,1,8),true,(42761/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[6, 17, 56, 49, 836, 58, 830],⟨areaIndex (2,8,9),true,(44347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[782, 40, 813, 18, 827, 21],⟨areaIndex (3,5,8),true,(138221/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 870, 852],⟨areaIndex (0,1,2),true,(60187/200000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 865, 847],⟨areaIndex (0,1,3),true,(272577/500000)⟩⟩, .regular ⟨.polynomial 75,[4, 862, 846],⟨areaIndex (0,1,4),true,(89261/250000)⟩⟩,
   .regular ⟨.polynomial 76,[866, 863, 8],⟨areaIndex (0,3,4),true,(318373/1000000)⟩⟩, .regular ⟨.polynomial 80,[861, 18, 818],⟨areaIndex (0,5,9),true,(334621/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[857, 848, 26],⟨areaIndex (1,2,7),true,(307601/1000000)⟩⟩, .regular ⟨.polynomial 84,[12, 842, 836],⟨areaIndex (2,3,4),true,(37759/125000)⟩⟩,
   .regular ⟨.polynomial 85,[13, 23, 831],⟨areaIndex (2,3,8),true,(14701/40000)⟩⟩, .regular ⟨.polynomial 87,[841, 9, 822],⟨areaIndex (2,5,9),true,(81547/200000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(81547/200000)⟩, ⟨areaIndex (2,3,8),true,(14701/40000)⟩, ⟨areaIndex (2,3,4),true,(37759/125000)⟩,
   ⟨areaIndex (1,2,7),true,(307601/1000000)⟩, ⟨areaIndex (0,5,9),true,(334621/1000000)⟩, ⟨areaIndex (0,3,4),true,(318373/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(89261/250000)⟩, ⟨areaIndex (0,1,3),true,(272577/500000)⟩, ⟨areaIndex (0,1,2),true,(60187/200000)⟩,
   ⟨areaIndex (3,5,8),true,(138221/1000000)⟩, ⟨areaIndex (2,8,9),true,(44347/200000)⟩, ⟨areaIndex (0,1,8),true,(42761/250000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 89,[835, 833, 12],⟨areaIndex (3,6,8),true,(172213/500000)⟩⟩, .regular ⟨.polynomial 91,[9, 857, 8, 862, 810],⟨areaIndex (0,1,6),true,(114941/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[881, 5, 49, 863, 823],⟨areaIndex (2,6,7),true,(60801/500000)⟩⟩, .regular ⟨.polynomial 93,[840, 836, 12, 838, 19],⟨areaIndex (3,5,7),true,(140931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[865, 841, 860, 52, 719],⟨areaIndex (2,3,6),true,(171531/1000000)⟩⟩, .regular ⟨.polynomial 31,[42, 878, 850, 12, 8, 10, 821],⟨areaIndex (1,4,7),true,(218843/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[670, 858, 851, 4, 45, 867, 33],⟨areaIndex (1,4,6),true,(17031/125000)⟩⟩, .regular ⟨.polynomial 110,[6, 7, 838, 55, 36, 849, 725],⟨areaIndex (6,8,9),true,(108163/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 849, 54, 887, 876, 869, 825],⟨areaIndex (2,4,6),true,(226493/1000000)⟩⟩, .regular ⟨.polynomial 114,[892, 850, 42, 888, 13, 870, 826],⟨areaIndex (2,5,6),true,(36889/250000)⟩⟩,
   .regular ⟨.polynomial 111,[18, 848, 48, 878, 17, 156, 826],⟨areaIndex (1,4,9),true,(258301/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 836, 14, 877, 24, 853, 38],⟨areaIndex (1,5,8),true,(144573/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144573/1000000)⟩, ⟨areaIndex (1,4,9),true,(258301/500000)⟩, ⟨areaIndex (2,5,6),true,(36889/250000)⟩,
   ⟨areaIndex (2,4,6),true,(226493/1000000)⟩, ⟨areaIndex (6,8,9),true,(108163/500000)⟩, ⟨areaIndex (1,4,6),true,(17031/125000)⟩,
   ⟨areaIndex (1,4,7),true,(218843/1000000)⟩, ⟨areaIndex (2,3,6),true,(171531/1000000)⟩, ⟨areaIndex (3,5,7),true,(140931/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(60801/500000)⟩, ⟨areaIndex (0,1,6),true,(114941/1000000)⟩, ⟨areaIndex (3,6,8),true,(172213/500000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 102,[49, 835, 865, 12, 34, 434, 812],⟨areaIndex (2,4,8),true,(207043/1000000)⟩⟩, .regular ⟨.polynomial 103,[15, 838, 853, 38, 859, 846, 731],⟨areaIndex (4,7,8),true,(19567/200000)⟩⟩,
   .regular ⟨.polynomial 104,[12, 893, 875],⟨areaIndex (0,1,2),true,(300941/1000000)⟩⟩, .regular ⟨.polynomial 106,[884, 879, 1],⟨areaIndex (0,4,7),true,(56767/200000)⟩⟩,
   .regular ⟨.polynomial 55,[877, 872, 11],⟨areaIndex (1,2,3),true,(357531/1000000)⟩⟩, .regular ⟨.polynomial 56,[878, 10, 8],⟨areaIndex (1,2,4),true,(455741/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[879, 870, 15],⟨areaIndex (1,2,7),true,(153801/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 851, 843],⟨areaIndex (3,5,9),true,(326931/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[22],⟨areaIndex (2,4,5),false,(87241/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[842, 882, 900, 19, 5, 15, 866],⟨areaIndex (4,6,7),true,(37997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,9, true⟩,[843, 883, 901, 20, 890, 11, 168],⟨areaIndex (4,6,9),true,(42669/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[844, 884, 902, 21, 889, 11, 865],⟨areaIndex (5,6,8),true,(51303/500000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(51303/500000)⟩, ⟨areaIndex (4,6,9),true,(42669/100000)⟩, ⟨areaIndex (4,6,7),true,(37997/250000)⟩,
   ⟨areaIndex (2,4,5),false,(87241/125000)⟩, ⟨areaIndex (3,5,9),true,(326931/1000000)⟩, ⟨areaIndex (1,2,7),true,(153801/500000)⟩,
   ⟨areaIndex (1,2,4),true,(455741/1000000)⟩, ⟨areaIndex (1,2,3),true,(357531/1000000)⟩, ⟨areaIndex (0,4,7),true,(56767/200000)⟩,
   ⟨areaIndex (0,1,2),true,(300941/1000000)⟩, ⟨areaIndex (4,7,8),true,(19567/200000)⟩, ⟨areaIndex (2,4,8),true,(207043/1000000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[838, 38, 893, 896, 9, 7, 6],⟨areaIndex (1,2,8),true,(165869/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 8,3,5, false⟩,[817, 17, 848, 1, 862, 5],⟨areaIndex (3,5,8),true,(69111/500000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(69111/500000)⟩, ⟨areaIndex (1,2,8),true,(165869/500000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(300941/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),false,(31327/100000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(56767/200000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(334621/1000000)⟩, ⟨areaIndex (1,2,4),true,(455741/1000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(153801/500000)⟩, ⟨areaIndex (1,2,8),true,(165869/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(37759/125000)⟩,
   ⟨areaIndex (2,3,8),true,(14701/40000)⟩, ⟨areaIndex (2,4,5),false,(87241/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(207043/1000000)⟩, ⟨areaIndex (2,4,9),true,(320643/1000000)⟩, ⟨areaIndex (2,5,6),true,(36889/250000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(69111/500000)⟩, ⟨areaIndex (3,6,8),true,(172213/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(26989/250000)⟩, ⟨areaIndex (4,6,7),true,(37997/250000)⟩,
   ⟨areaIndex (4,6,9),true,(42669/100000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(51303/500000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  have hsub : exported.all (state68.contains) = true := by decide +kernel
  intro e he
  exact hb69 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmmStage0
