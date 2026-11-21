module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpLmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2033/15625),(477467/1000000)), ((8289/50000),(201211/500000)), ((587459/1000000),(176057/200000)), ((649713/1000000),(907/1000)), ((32989/125000),(123409/250000)), ((163473/250000),(1)), ((388031/1000000),(168177/250000)), ((1627/12500),(134957/500000)), ((19419/40000),(438819/500000)), ((201859/500000),(380721/500000)), ((107659/1000000),(95863/250000)), ((403031/1000000),(811603/1000000)), ((797803/1000000),(1)), ((130157/1000000),(1407/2500))]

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
   Bracket.fact (0,6,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,6,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,9) true, Bracket.fact (6,7,9) false,
   Bracket.fact (1,6,7) true, Bracket.fact (3,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(1750482117/2500000000)⟩, ⟨areaIndex (4,6,9),false,(7325174489/12500000000)⟩, ⟨areaIndex (4,5,9),false,(30232122523/50000000000)⟩,
   ⟨areaIndex (4,5,6),false,(7677540469/15625000000)⟩, ⟨areaIndex (3,4,6),false,(15718392973/25000000000)⟩, ⟨areaIndex (2,4,6),false,(5524097077/12500000000)⟩,
   ⟨areaIndex (2,4,5),false,(156864578023/250000000000)⟩, ⟨areaIndex (2,3,5),false,(945366313/1000000000)⟩, ⟨areaIndex (1,5,9),false,(115940123/125000000)⟩,
   ⟨areaIndex (1,4,9),false,(205361858319/250000000000)⟩, ⟨areaIndex (1,4,5),false,(123409/250000)⟩, ⟨areaIndex (1,3,5),false,(49229123/50000000)⟩,
   ⟨areaIndex (1,3,4),false,(192615590971/250000000000)⟩, ⟨areaIndex (1,2,9),false,(201061707/500000000)⟩, ⟨areaIndex (1,2,4),false,(142901/200000)⟩,
   ⟨areaIndex (1,2,3),false,(129611207/200000000)⟩, ⟨areaIndex (0,3,6),false,(159064321341/250000000000)⟩, ⟨areaIndex (0,3,4),false,(91594882611/125000000000)⟩,
   ⟨areaIndex (0,2,9),false,(110516871981/200000000000)⟩, ⟨areaIndex (0,2,4),false,(3242098927/3906250000)⟩, ⟨areaIndex (0,2,3),false,(171115691381/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(255903438263/500000000000)⟩, ⟨areaIndex (0,1,4),false,(222986837469/500000000000)⟩, ⟨areaIndex (0,1,3),false,(325160264463/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(68230511767/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(370925881737/1000000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(257423451/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(77625012003/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(2085976917/12500000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(432975984551/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (1750482117/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true false
      [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12])] (7325174489/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (30232122523/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (7677540469/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (15718392973/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (5524097077/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (156864578023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945366313/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (115940123/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (205361858319/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (49229123/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (192615590971/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (201061707/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (142901/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (129611207/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (159064321341/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (91594882611/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (110516871981/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (3242098927/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (171115691381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (255903438263/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (222986837469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (325160264463/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (68230511767/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (370925881737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (257423451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (77625012003/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (2085976917/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (432975984551/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (1,2,3) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,2,4,6⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨1,2,3,5,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,0,1,6,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨6,0,1,2,3⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨6,0,1,2,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 1 2 4 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 3 1 2 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 2 4 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 4 0 2 5 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 4 2 5 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 4 2 5 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 6 0 2 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 8 0 2 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 3 0 1 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 1 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 6 0 1 3 4

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 6 0 1 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 6 0 1 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 7 0 1 4 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 0 1 2 3

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 0 1 2 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 8 0 1 2 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 1 2 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 5 8 0 1 2 3

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 8 0 1 2 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 6 7 0 1 2 4

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,4,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,4,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,6,7)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,2,3,6)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,4,6)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,5,6)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,6,7)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,5,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,5,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms69 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1156/625),[(0,4,7)]), ((-1156/625),[(1,4,7)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (0,1,4) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,3,4) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,3,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,3,6) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (0,3,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (0,4,6) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (0,4,7) 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (1,2,4) 6

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,2,7) 6

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (2,4,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (2,5,7) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (2,5,9) 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (5,6,7) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨4,0,1,7,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨6,0,1,2,4⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨6,1,2,4,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,4,5,6,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 2 5 0 3 8 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 4 8 0 1 2 3

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 5 8 0 1 2 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 5 8 0 1 3 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 7 8 0 1 2 3

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (0,1,2,6)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,1,3,6)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (0,1,6,7)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,4,7,8)

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (1,2,5,8)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (4,7,8,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def terms101 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation102 : Relation := .fan (0,2,3) 7

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (3,5,9) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (4,8,9) 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨2,0,1,5,6⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨4,6,7,8,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,4,5,6,9⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 0 3 1 2 5 7

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 1 7 2 3 5 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (0,3,4,6)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (0,5,7,8)

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (1,3,4,6)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (1,4,5,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (1,4,7,9)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (2,3,4,7)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (2,3,5,7)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .affine (4,5,6,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (4,5,7,9)

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .affine (4,5,8,9)

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .fan (0,5,7) 8

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .fan (2,3,8) 7

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .fan (3,4,6) 7

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .fan (4,5,6) 8

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .fan (4,5,9) 7

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨3,0,4,6,7⟩

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .plucker ⟨4,5,6,7,9⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .six 7 9 1 2 4 8

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .affine (0,2,6,9)

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .affine (1,2,7,9)

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (1,3,4,7)

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .affine (1,3,7,8)

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .affine (2,3,5,8)

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .fan (1,3,4) 7

def clause138 : Clause := [(relation138.index facts true).getD []]

def relation139 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .plucker ⟨2,0,1,6,9⟩

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause143 : Clause := [(relation143.index facts true).getD []]

def relation144 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .six 2 5 1 4 8 9

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .six 2 6 0 1 3 8

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .affine (0,1,2,3)

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .affine (1,3,5,8)

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .affine (4,5,6,9)

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .fan (1,2,8) 6

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .fan (3,6,8) 7

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .plucker ⟨2,0,1,3,6⟩

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .plucker ⟨8,0,3,4,6⟩

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .six 0 6 1 2 4 9

def clause154 : Clause := [(relation154.index facts true).getD []]

def relation155 : Relation := .six 2 6 0 1 5 7

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .affine (1,2,3,4)

def clause156 : Clause := [(relation156.index facts false).getD []]

def relation157 : Relation := .affine (1,4,5,9)

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .affine (2,5,6,9)

def clause158 : Clause := [(relation158.index facts false).getD []]

def relation159 : Relation := .affine (2,6,7,9)

def clause159 : Clause := [(relation159.index facts true).getD []]

def relation160 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause160 : Clause := [(relation160.index facts false).getD []]

def relation161 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause161 : Clause := [(relation161.index facts false).getD []]

def relation162 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause162 : Clause := [(relation162.index facts true).getD []]

def relation163 : Relation := .affine (2,4,5,7)

def clause163 : Clause := [(relation163.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161, clause162, clause163]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   clause68_holds S hs,
   clause69_holds S hs,
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   clause101_holds S hs,
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation160 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation161 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation162 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation163 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[24, 75, 59],⟨areaIndex (0,1,6),false,(155153/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 70, 53],⟨areaIndex (0,1,7),false,(464321/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 61, 55],⟨areaIndex (2,3,6),false,(462057/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 54, 36],⟨areaIndex (1,5,8),false,(76909/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 47, 37],⟨areaIndex (2,4,8),false,(441459/1000000)⟩⟩, .regular ⟨.polynomial 5,[85, 70, 84, 78, 24],⟨areaIndex (0,1,9),true,(264553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 70, 84, 80, 4],⟨areaIndex (0,2,5),true,(201069/1000000)⟩⟩, .regular ⟨.polynomial 7,[87, 62, 86, 67, 21],⟨areaIndex (0,1,3),true,(309981/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[88, 63, 87, 68, 31],⟨areaIndex (1,2,4),true,(13623/40000)⟩⟩, .regular ⟨.polynomial 8,[89, 63, 87, 69, 32],⟨areaIndex (1,2,5),true,(168819/500000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 63, 2, 69, 9],⟨areaIndex (1,2,3),true,(4413/12500)⟩⟩, .regular ⟨.polynomial 10,[10, 25, 90, 70, 91],⟨areaIndex (1,4,6),false,(15217/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,6),false,(15217/50000)⟩, ⟨areaIndex (1,2,3),true,(4413/12500)⟩, ⟨areaIndex (1,2,5),true,(168819/500000)⟩,
   ⟨areaIndex (1,2,4),true,(13623/40000)⟩, ⟨areaIndex (0,1,3),true,(309981/1000000)⟩, ⟨areaIndex (0,2,5),true,(201069/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(264553/1000000)⟩, ⟨areaIndex (2,4,8),false,(441459/1000000)⟩, ⟨areaIndex (1,5,8),false,(76909/250000)⟩,
   ⟨areaIndex (2,3,6),false,(462057/1000000)⟩, ⟨areaIndex (0,1,7),false,(464321/1000000)⟩, ⟨areaIndex (0,1,6),false,(155153/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 65, 71, 67, 27],⟨areaIndex (1,4,6),true,(61379/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 66, 72, 67, 28],⟨areaIndex (1,5,6),true,(74023/500000)⟩⟩,
   .regular ⟨.polynomial 13,[94, 60, 90, 72, 28],⟨areaIndex (0,2,7),true,(205383/1000000)⟩⟩, .regular ⟨.polynomial 14,[90, 73, 0, 74, 39],⟨areaIndex (2,6,7),true,(26409/200000)⟩⟩,
   .regular ⟨.polynomial 15,[88, 68, 85, 71, 39],⟨areaIndex (3,4,7),true,(118029/1000000)⟩⟩, .regular ⟨.polynomial 16,[88, 54, 86, 56, 33],⟨areaIndex (3,5,7),true,(7111/50000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 0, 70, 66, 29],⟨areaIndex (2,3,7),true,(29137/250000)⟩⟩, .regular ⟨.polynomial 18,[8, 57, 73, 66, 26],⟨areaIndex (1,3,9),true,(86231/500000)⟩⟩,
   .regular ⟨.polynomial 19,[96, 71, 86, 11, 42],⟨areaIndex (2,4,8),true,(16131/100000)⟩⟩, .regular ⟨.polynomial 20,[100, 66, 86, 12, 40],⟨areaIndex (1,4,9),true,(94641/250000)⟩⟩,
   .regular ⟨.polynomial 21,[94, 73, 88, 77, 44],⟨areaIndex (3,4,8),true,(172111/1000000)⟩⟩, .regular ⟨.polynomial 22,[101, 62, 94, 9, 34],⟨areaIndex (0,5,6),true,(6719/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(6719/62500)⟩, ⟨areaIndex (3,4,8),true,(172111/1000000)⟩, ⟨areaIndex (1,4,9),true,(94641/250000)⟩,
   ⟨areaIndex (2,4,8),true,(16131/100000)⟩, ⟨areaIndex (1,3,9),true,(86231/500000)⟩, ⟨areaIndex (2,3,7),true,(29137/250000)⟩,
   ⟨areaIndex (3,5,7),true,(7111/50000)⟩, ⟨areaIndex (3,4,7),true,(118029/1000000)⟩, ⟨areaIndex (2,6,7),true,(26409/200000)⟩,
   ⟨areaIndex (0,2,7),true,(205383/1000000)⟩, ⟨areaIndex (1,5,6),true,(74023/500000)⟩, ⟨areaIndex (1,4,6),true,(61379/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[63, 50, 62, 53, 24],⟨areaIndex (3,5,8),true,(64617/500000)⟩⟩, .regular ⟨.polynomial 24,[100, 78, 95, 84, 24],⟨areaIndex (2,3,6),true,(222979/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[101, 12, 2, 85, 25],⟨areaIndex (2,5,6),true,(76589/500000)⟩⟩, .regular ⟨.polynomial 26,[86, 66, 80, 0, 24],⟨areaIndex (1,5,6),true,(85257/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 73, 93, 84, 37],⟨areaIndex (0,2,9),true,(6737/40000)⟩⟩, .regular ⟨.polynomial 28,[94, 56, 91, 60, 31],⟨areaIndex (0,7,9),true,(149657/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[63, 110, 73, 109, 9, 108, 36],⟨areaIndex (0,1,8),true,(106613/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 100, 77, 23, 89, 103, 51],⟨areaIndex (1,4,7),true,(85983/500000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 12, 63, 21, 77, 84, 44],⟨areaIndex (2,7,9),true,(24277/250000)⟩⟩, .regular ⟨.polynomial 32,[26, 84, 76, 112, 96, 24, 43],⟨areaIndex (0,2,8),true,(154607/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 85, 62, 25, 77, 2, 44],⟨areaIndex (2,7,8),true,(37281/250000)⟩⟩, .regular ⟨.polynomial 34,[78, 13, 61, 26, 77, 86, 45],⟨areaIndex (2,8,9),true,(188047/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(188047/1000000)⟩, ⟨areaIndex (2,7,8),true,(37281/250000)⟩, ⟨areaIndex (0,2,8),true,(154607/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24277/250000)⟩, ⟨areaIndex (1,4,7),true,(85983/500000)⟩, ⟨areaIndex (0,1,8),true,(106613/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(149657/1000000)⟩, ⟨areaIndex (0,2,9),true,(6737/40000)⟩, ⟨areaIndex (1,5,6),true,(85257/500000)⟩,
   ⟨areaIndex (2,5,6),true,(76589/500000)⟩, ⟨areaIndex (2,3,6),true,(222979/1000000)⟩, ⟨areaIndex (3,5,8),true,(64617/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[112, 86, 82, 113, 103, 95, 24],⟨areaIndex (0,2,7),true,(245983/1000000)⟩⟩, .regular ⟨.polynomial 36,[83, 6, 104, 94, 0, 88, 56],⟨areaIndex (1,7,8),true,(26659/200000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 85, 103, 27, 32, 87, 58],⟨areaIndex (1,4,9),true,(107847/250000)⟩⟩, .regular ⟨.polynomial 38,[118, 82, 90, 32, 105, 29, 45],⟨areaIndex (0,1,8),true,(60599/500000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 115, 112, 99, 119, 14, 45],⟨areaIndex (0,1,3),true,(314459/1000000)⟩⟩, .regular ⟨.polynomial 40,[95, 116, 112, 100, 119, 15, 64],⟨areaIndex (2,5,6),true,(21379/125000)⟩⟩,
   .regular ⟨.polynomial 41,[121, 83, 3, 117, 107, 101, 47],⟨areaIndex (0,1,9),true,(295541/1000000)⟩⟩, .regular ⟨.polynomial 41,[122, 84, 4, 118, 108, 102, 64],⟨areaIndex (2,4,6),true,(25519/100000)⟩⟩,
   .regular ⟨.polynomial 42,[123, 11, 109, 102, 1, 90, 53],⟨areaIndex (0,2,7),true,(151077/500000)⟩⟩, .regular ⟨.polynomial 43,[125, 28, 34, 112, 4, 91, 65],⟨areaIndex (1,4,7),true,(93897/500000)⟩⟩,
   .regular ⟨.polynomial 44,[105, 113, 121, 0, 123, 92, 70],⟨areaIndex (4,6,7),true,(76301/500000)⟩⟩, .regular ⟨.polynomial 45,[127, 79, 105, 113, 2, 98, 42],⟨areaIndex (0,1,7),true,(45301/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(45301/250000)⟩, ⟨areaIndex (4,6,7),true,(76301/500000)⟩, ⟨areaIndex (1,4,7),true,(93897/500000)⟩,
   ⟨areaIndex (0,2,7),true,(151077/500000)⟩, ⟨areaIndex (2,4,6),true,(25519/100000)⟩, ⟨areaIndex (0,1,9),true,(295541/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(21379/125000)⟩, ⟨areaIndex (0,1,3),true,(314459/1000000)⟩, ⟨areaIndex (0,1,8),true,(60599/500000)⟩,
   ⟨areaIndex (1,4,9),true,(107847/250000)⟩, ⟨areaIndex (1,7,8),true,(26659/200000)⟩, ⟨areaIndex (0,2,7),true,(245983/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[128, 78, 104, 114, 19, 99, 69],⟨areaIndex (2,4,8),true,(199593/1000000)⟩⟩, .regular ⟨.polynomial 47,[129, 24, 38, 112, 8, 92, 69],⟨areaIndex (1,5,8),true,(57349/500000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 76, 106, 113, 7, 93, 46],⟨areaIndex (0,2,9),true,(201801/1000000)⟩⟩, .regular ⟨.polynomial 49,[131, 4, 127, 101, 130, 35, 65],⟨areaIndex (0,6,7),true,(33501/200000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 121, 104],⟨areaIndex (0,1,3),true,(91801/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 119, 104],⟨areaIndex (0,1,4),true,(153599/500000)⟩⟩,
   .regular ⟨.polynomial 52,[76, 11, 119],⟨areaIndex (1,4,9),true,(543567/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 124, 36],⟨areaIndex (0,2,3),true,(255851/500000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 122, 7],⟨areaIndex (0,2,4),true,(559/1250)⟩⟩, .regular ⟨.polynomial 55,[125, 123, 34],⟨areaIndex (0,3,4),true,(358111/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[126, 121, 33],⟨areaIndex (0,3,5),true,(157617/500000)⟩⟩, .regular ⟨.polynomial 57,[128, 7, 96],⟨areaIndex (0,3,6),true,(70701/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(70701/200000)⟩, ⟨areaIndex (0,3,5),true,(157617/500000)⟩, ⟨areaIndex (0,3,4),true,(358111/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(559/1250)⟩, ⟨areaIndex (0,2,3),true,(255851/500000)⟩, ⟨areaIndex (1,4,9),true,(543567/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(153599/500000)⟩, ⟨areaIndex (0,1,3),true,(91801/250000)⟩, ⟨areaIndex (0,6,7),true,(33501/200000)⟩,
   ⟨areaIndex (0,2,9),true,(201801/1000000)⟩, ⟨areaIndex (1,5,8),true,(57349/500000)⟩, ⟨areaIndex (2,4,8),true,(199593/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[119, 113, 34],⟨areaIndex (1,2,3),true,(408979/1000000)⟩⟩, .regular ⟨.polynomial 59,[120, 48, 17],⟨areaIndex (1,2,4),true,(117737/250000)⟩⟩,
   .regular ⟨.polynomial 60,[121, 34, 20],⟨areaIndex (1,2,5),true,(217273/500000)⟩⟩, .regular ⟨.polynomial 61,[122, 113, 47],⟨areaIndex (1,2,7),true,(63609/200000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 26, 92],⟨areaIndex (1,5,7),true,(340993/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 108, 98],⟨areaIndex (2,4,5),true,(385593/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[112, 33, 97],⟨areaIndex (2,4,9),true,(70777/250000)⟩⟩, .regular ⟨.polynomial 65,[110, 32, 95],⟨areaIndex (2,5,7),true,(83781/250000)⟩⟩,
   .regular ⟨.polynomial 66,[111, 32, 94],⟨areaIndex (2,5,9),true,(374047/1000000)⟩⟩, .support 67 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [5, 82] ⟨areaIndex (1,7,9),true,(193027/1000000)⟩,
   .regular ⟨.polynomial 68,[110],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 69,[5],⟨areaIndex (2,3,4),false,(614407/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(614407/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(193027/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(374047/1000000)⟩, ⟨areaIndex (2,5,7),true,(83781/250000)⟩, ⟨areaIndex (2,4,9),true,(70777/250000)⟩,
   ⟨areaIndex (2,4,5),true,(385593/1000000)⟩, ⟨areaIndex (1,5,7),true,(340993/1000000)⟩, ⟨areaIndex (1,2,7),true,(63609/200000)⟩,
   ⟨areaIndex (1,2,5),true,(217273/500000)⟩, ⟨areaIndex (1,2,4),true,(117737/250000)⟩, ⟨areaIndex (1,2,3),true,(408979/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[96, 131, 147, 149, 95, 92],⟨areaIndex (0,3,6),false,(566389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,4, false⟩,[97, 132, 148, 150, 95, 92],⟨areaIndex (0,4,6),false,(3119/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,1,4, false⟩,[98, 133, 149, 151, 20, 88],⟨areaIndex (1,4,6),false,(120603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[99, 134, 150, 152, 19, 14],⟨areaIndex (2,3,6),true,(125491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,5, false⟩,[100, 135, 151, 153, 69, 13],⟨areaIndex (2,5,6),true,(21659/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[101, 136, 152, 154, 32, 13],⟨areaIndex (2,6,7),true,(169069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,4, false⟩,[102, 137, 153, 155, 20, 133, 127],⟨areaIndex (3,4,6),true,(404331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[103, 138, 154, 156, 146, 33, 125],⟨areaIndex (4,6,7),true,(33909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[104, 139, 155, 157, 144, 15, 12],⟨areaIndex (5,6,7),true,(311199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[105, 140, 156, 158, 144, 31, 124],⟨areaIndex (5,6,8),true,(49457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[106, 141, 157, 159, 52, 12, 49],⟨areaIndex (6,7,9),true,(137581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[106, 135, 152, 35, 107, 98],⟨areaIndex (1,2,7),false,(511491/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(511491/1000000)⟩, ⟨areaIndex (6,7,9),true,(137581/1000000)⟩, ⟨areaIndex (5,6,8),true,(49457/500000)⟩,
   ⟨areaIndex (5,6,7),true,(311199/1000000)⟩, ⟨areaIndex (4,6,7),true,(33909/200000)⟩, ⟨areaIndex (3,4,6),true,(404331/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(169069/1000000)⟩, ⟨areaIndex (2,5,6),true,(21659/125000)⟩, ⟨areaIndex (2,3,6),true,(125491/500000)⟩,
   ⟨areaIndex (1,4,6),false,(120603/500000)⟩, ⟨areaIndex (0,4,6),false,(3119/6250)⟩, ⟨areaIndex (0,3,6),false,(566389/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[107, 136, 153, 36, 162, 95],⟨areaIndex (1,5,7),false,(8621/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[107, 136, 151, 45, 109, 99],⟨areaIndex (1,2,8),false,(121913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[108, 137, 152, 46, 164, 96],⟨areaIndex (1,5,8),false,(53673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[109, 138, 153, 47, 42, 23, 133],⟨areaIndex (2,7,8),true,(22943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[110, 139, 154, 48, 30, 143],⟨areaIndex (3,4,8),true,(4551/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[111, 140, 155, 49, 156, 43],⟨areaIndex (4,7,8),true,(97341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[17, 127, 38, 159, 110, 165],⟨areaIndex (0,2,7),false,(27967/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,4, false⟩,[18, 128, 39, 160, 108, 17],⟨areaIndex (0,4,7),false,(287033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,2,5, false⟩,[19, 129, 40, 161, 85, 21, 15],⟨areaIndex (2,5,7),false,(547679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,4, false⟩,[20, 130, 41, 162, 35, 14],⟨areaIndex (3,4,7),true,(125191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[21, 131, 42, 163, 35, 133],⟨areaIndex (3,5,7),true,(82857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[3, 5, 156, 161, 160, 65],⟨areaIndex (0,8,9),true,(68337/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(68337/500000)⟩, ⟨areaIndex (3,5,7),true,(82857/500000)⟩, ⟨areaIndex (3,4,7),true,(125191/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(547679/1000000)⟩, ⟨areaIndex (0,4,7),false,(287033/500000)⟩, ⟨areaIndex (0,2,7),false,(27967/50000)⟩,
   ⟨areaIndex (4,7,8),true,(97341/1000000)⟩, ⟨areaIndex (3,4,8),true,(4551/25000)⟩, ⟨areaIndex (2,7,8),true,(22943/125000)⟩,
   ⟨areaIndex (1,5,8),false,(53673/200000)⟩, ⟨areaIndex (1,2,8),false,(121913/250000)⟩, ⟨areaIndex (1,5,7),false,(8621/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 6,0,4, true⟩,[111, 20, 149, 155, 42, 39, 38],⟨areaIndex (0,4,6),true,(66919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,1,4, true⟩,[112, 21, 150, 156, 35, 152],⟨areaIndex (1,4,6),true,(141467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[113, 22, 151, 157, 149, 49, 9],⟨areaIndex (4,6,8),true,(60537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,1, false⟩,[113, 55, 1, 158, 179, 45],⟨areaIndex (0,1,6),true,(11903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,9, false⟩,[114, 56, 2, 159, 121, 118, 165],⟨areaIndex (0,6,9),false,(75153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[115, 57, 3, 160, 112, 30, 141],⟨areaIndex (3,5,6),false,(207241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[18, 24, 152, 161, 180, 95, 166],⟨areaIndex (0,5,6),true,(36617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,2,4, true⟩,[19, 25, 153, 162, 117, 149],⟨areaIndex (2,4,6),false,(109443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[20, 26, 154, 163, 19, 11],⟨areaIndex (5,6,7),false,(538463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[116, 10, 40, 157, 44, 153],⟨areaIndex (2,3,7),true,(134387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[116, 139, 56, 157, 156, 26, 25],⟨areaIndex (6,7,8),true,(151893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[116, 138, 37, 61, 129, 128],⟨areaIndex (0,1,7),false,(219197/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(219197/500000)⟩, ⟨areaIndex (6,7,8),true,(151893/1000000)⟩, ⟨areaIndex (2,3,7),true,(134387/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(538463/1000000)⟩, ⟨areaIndex (2,4,6),false,(109443/250000)⟩, ⟨areaIndex (0,5,6),true,(36617/250000)⟩,
   ⟨areaIndex (3,5,6),false,(207241/250000)⟩, ⟨areaIndex (0,6,9),false,(75153/200000)⟩, ⟨areaIndex (0,1,6),true,(11903/125000)⟩,
   ⟨areaIndex (4,6,8),true,(60537/500000)⟩, ⟨areaIndex (1,4,6),true,(141467/1000000)⟩, ⟨areaIndex (0,4,6),true,(66919/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[36, 14, 154, 2, 188, 55, 54],⟨areaIndex (0,1,7),true,(149259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[38, 14, 41, 3, 184, 49, 6],⟨areaIndex (0,6,7),true,(7887/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,6, false⟩,[116, 143, 153, 61, 185, 13, 7],⟨areaIndex (0,6,8),true,(18227/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[18, 139, 23, 154, 191, 189, 2],⟨areaIndex (0,1,8),true,(79741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[10, 31, 149, 17, 159, 43, 153],⟨areaIndex (2,7,9),true,(12453/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,9, false⟩,[116, 31, 14, 146, 46, 44, 154],⟨areaIndex (2,8,9),true,(200521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,4,9, false⟩,[117, 32, 15, 147, 116, 115],⟨areaIndex (4,8,9),false,(479399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[116, 32, 146, 35, 16, 145],⟨areaIndex (4,7,8),true,(49967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[117, 33, 147, 36, 117],⟨areaIndex (6,7,9),false,(323469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[2, 142, 148, 1, 182, 21],⟨areaIndex (0,7,9),true,(20143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[13, 11, 146, 36, 157, 23],⟨areaIndex (3,5,8),true,(4697/31250)⟩⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1156/625)⟩ [186, 141] ⟨areaIndex (1,4,7),true,(211727/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(211727/1000000)⟩, ⟨areaIndex (3,5,8),true,(4697/31250)⟩, ⟨areaIndex (0,7,9),true,(20143/125000)⟩,
   ⟨areaIndex (6,7,9),false,(323469/1000000)⟩, ⟨areaIndex (4,7,8),true,(49967/500000)⟩, ⟨areaIndex (4,8,9),false,(479399/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(200521/1000000)⟩, ⟨areaIndex (2,7,9),true,(12453/100000)⟩, ⟨areaIndex (0,1,8),true,(79741/500000)⟩,
   ⟨areaIndex (0,6,8),true,(18227/125000)⟩, ⟨areaIndex (0,6,7),true,(7887/40000)⟩, ⟨areaIndex (0,1,7),true,(149259/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[20, 195, 179],⟨areaIndex (0,1,2),true,(35153/125000)⟩⟩, .regular ⟨.polynomial 1,[12, 190, 173],⟨areaIndex (0,1,3),true,(242259/500000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 188, 173],⟨areaIndex (0,1,4),true,(172741/500000)⟩⟩, .regular ⟨.polynomial 72,[191, 189, 34],⟨areaIndex (0,3,4),true,(9201/25000)⟩⟩,
   .regular ⟨.polynomial 73,[192, 187, 5],⟨areaIndex (0,3,5),true,(21019/62500)⟩⟩, .regular ⟨.polynomial 74,[194, 15, 162],⟨areaIndex (0,3,6),true,(15327/40000)⟩⟩,
   .regular ⟨.polynomial 75,[195, 8, 161],⟨areaIndex (0,3,9),true,(43393/125000)⟩⟩, .regular ⟨.polynomial 76,[193, 16, 28],⟨areaIndex (0,4,6),true,(35989/100000)⟩⟩,
   .regular ⟨.polynomial 77,[194, 189, 12],⟨areaIndex (0,4,7),true,(142967/500000)⟩⟩, .regular ⟨.polynomial 78,[188, 31, 85],⟨areaIndex (1,2,4),true,(489657/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[189, 180, 52],⟨areaIndex (1,2,7),true,(355069/1000000)⟩⟩, .regular ⟨.polynomial 80,[177, 18, 162],⟨areaIndex (2,4,9),true,(31053/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(31053/100000)⟩, ⟨areaIndex (1,2,7),true,(355069/1000000)⟩, ⟨areaIndex (1,2,4),true,(489657/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(142967/500000)⟩, ⟨areaIndex (0,4,6),true,(35989/100000)⟩, ⟨areaIndex (0,3,9),true,(43393/125000)⟩,
   ⟨areaIndex (0,3,6),true,(15327/40000)⟩, ⟨areaIndex (0,3,5),true,(21019/62500)⟩, ⟨areaIndex (0,3,4),true,(9201/25000)⟩,
   ⟨areaIndex (0,1,4),true,(172741/500000)⟩, ⟨areaIndex (0,1,3),true,(242259/500000)⟩, ⟨areaIndex (0,1,2),true,(35153/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 81,[175, 44, 160],⟨areaIndex (2,5,7),true,(46193/125000)⟩⟩, .regular ⟨.polynomial 82,[176, 19, 159],⟨areaIndex (2,5,9),true,(386521/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[52, 162, 27],⟨areaIndex (5,6,7),true,(343807/1000000)⟩⟩, .regular ⟨.polynomial 5,[14, 200, 12, 84, 154],⟨areaIndex (0,1,9),true,(6383/20000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 200, 214, 91, 28],⟨areaIndex (0,2,5),true,(243073/1000000)⟩⟩, .regular ⟨.polynomial 84,[203, 19, 202, 198, 45],⟨areaIndex (0,8,9),true,(27707/200000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 191, 16, 197, 153],⟨areaIndex (0,1,6),true,(1717/15625)⟩⟩, .regular ⟨.polynomial 9,[18, 192, 17, 198, 138],⟨areaIndex (1,2,3),true,(28687/62500)⟩⟩,
   .regular ⟨.polynomial 11,[10, 193, 199, 195, 155],⟨areaIndex (1,4,6),true,(18019/125000)⟩⟩, .regular ⟨.polynomial 16,[16, 178, 210, 180, 68],⟨areaIndex (3,5,7),true,(169173/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 0, 194, 190, 153],⟨areaIndex (2,3,7),true,(144417/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 11, 208, 13, 152],⟨areaIndex (0,2,4),true,(17009/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(17009/31250)⟩, ⟨areaIndex (2,3,7),true,(144417/1000000)⟩, ⟨areaIndex (3,5,7),true,(169173/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(18019/125000)⟩, ⟨areaIndex (1,2,3),true,(28687/62500)⟩, ⟨areaIndex (0,1,6),true,(1717/15625)⟩,
   ⟨areaIndex (0,8,9),true,(27707/200000)⟩, ⟨areaIndex (0,2,5),true,(243073/1000000)⟩, ⟨areaIndex (0,1,9),true,(6383/20000)⟩,
   ⟨areaIndex (5,6,7),true,(343807/1000000)⟩, ⟨areaIndex (2,5,9),true,(386521/1000000)⟩, ⟨areaIndex (2,5,7),true,(46193/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[20, 195, 210, 199, 166],⟨areaIndex (3,4,8),true,(18411/100000)⟩⟩, .regular ⟨.polynomial 85,[16, 196, 211, 25, 167],⟨areaIndex (4,7,8),true,(51889/500000)⟩⟩,
   .regular ⟨.polynomial 24,[221, 199, 20, 205, 145],⟨areaIndex (2,3,6),true,(285423/1000000)⟩⟩, .regular ⟨.polynomial 86,[222, 6, 19, 206, 146],⟨areaIndex (2,4,6),true,(151063/500000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 120, 45, 207, 147],⟨areaIndex (2,5,6),true,(190001/1000000)⟩⟩, .regular ⟨.polynomial 26,[208, 188, 202, 0, 146],⟨areaIndex (1,5,6),true,(88963/500000)⟩⟩,
   .regular ⟨.polynomial 87,[209, 70, 200, 2, 75],⟨areaIndex (2,6,7),true,(90929/500000)⟩⟩, .regular ⟨.polynomial 88,[71, 178, 182, 16, 34],⟨areaIndex (4,5,7),true,(18449/125000)⟩⟩,
   .regular ⟨.polynomial 89,[217, 177, 14, 183, 37],⟨areaIndex (0,7,9),true,(32301/200000)⟩⟩, .regular ⟨.polynomial 30,[23, 222, 199, 31, 22, 29, 173],⟨areaIndex (1,4,7),true,(258629/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 205, 182, 24, 197, 0, 164],⟨areaIndex (2,7,8),true,(52649/250000)⟩⟩, .regular ⟨.polynomial 34,[198, 100, 181, 25, 21, 206, 165],⟨areaIndex (2,8,9),true,(267477/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(267477/1000000)⟩, ⟨areaIndex (2,7,8),true,(52649/250000)⟩, ⟨areaIndex (1,4,7),true,(258629/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(32301/200000)⟩, ⟨areaIndex (4,5,7),true,(18449/125000)⟩, ⟨areaIndex (2,6,7),true,(90929/500000)⟩,
   ⟨areaIndex (1,5,6),true,(88963/500000)⟩, ⟨areaIndex (2,5,6),true,(190001/1000000)⟩, ⟨areaIndex (2,4,6),true,(151063/500000)⟩,
   ⟨areaIndex (2,3,6),true,(285423/1000000)⟩, ⟨areaIndex (4,7,8),true,(51889/500000)⟩, ⟨areaIndex (3,4,8),true,(18411/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[12, 206, 202, 17, 27, 215, 65],⟨areaIndex (1,4,6),true,(156309/1000000)⟩⟩, .regular ⟨.polynomial 37,[34, 204, 222, 17, 21, 206, 177],⟨areaIndex (1,4,9),true,(548227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 205, 223, 18, 22, 207, 167],⟨areaIndex (0,2,3),true,(114201/200000)⟩⟩, .regular ⟨.polynomial 90,[227, 25, 193, 22, 32, 202, 88],⟨areaIndex (0,8,9),true,(74999/500000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 201, 2, 235, 225, 219, 56],⟨areaIndex (0,1,9),true,(337291/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 48, 226, 30, 0, 207, 170],⟨areaIndex (0,2,7),true,(19527/50000)⟩⟩,
   .regular ⟨.polynomial 91,[41, 17, 22, 228, 3, 213, 185],⟨areaIndex (2,4,8),true,(7091/31250)⟩⟩, .regular ⟨.polynomial 92,[42, 191, 32, 226, 54, 206, 72],⟨areaIndex (1,5,8),true,(38857/250000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 190, 220, 227, 3, 207, 77],⟨areaIndex (0,2,9),true,(24657/100000)⟩⟩, .regular ⟨.polynomial 93,[43, 193, 217, 228, 234, 1, 57],⟨areaIndex (3,5,8),true,(31097/200000)⟩⟩,
   .regular ⟨.polynomial 94,[45, 202, 26, 227, 44, 11, 186],⟨areaIndex (1,7,8),true,(199721/1000000)⟩⟩, .regular ⟨.polynomial 95,[28, 242, 226],⟨areaIndex (0,1,2),true,(18493/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(18493/62500)⟩, ⟨areaIndex (1,7,8),true,(199721/1000000)⟩, ⟨areaIndex (3,5,8),true,(31097/200000)⟩,
   ⟨areaIndex (0,2,9),true,(24657/100000)⟩, ⟨areaIndex (1,5,8),true,(38857/250000)⟩, ⟨areaIndex (2,4,8),true,(7091/31250)⟩,
   ⟨areaIndex (0,2,7),true,(19527/50000)⟩, ⟨areaIndex (0,1,9),true,(337291/1000000)⟩, ⟨areaIndex (0,8,9),true,(74999/500000)⟩,
   ⟨areaIndex (0,2,3),true,(114201/200000)⟩, ⟨areaIndex (1,4,9),true,(548227/1000000)⟩, ⟨areaIndex (1,4,6),true,(156309/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 96,[167, 95, 221],⟨areaIndex (0,1,3),false,(314271/500000)⟩⟩, .regular ⟨.polynomial 96,[47, 168, 222],⟨areaIndex (0,3,6),true,(84473/200000)⟩⟩,
   .regular ⟨.polynomial 97,[169, 61, 220],⟨areaIndex (0,6,7),true,(47273/200000)⟩⟩, .regular ⟨.polynomial 53,[9, 240, 28],⟨areaIndex (0,2,3),true,(627957/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[240, 238, 27],⟨areaIndex (0,3,4),true,(37011/100000)⟩⟩, .regular ⟨.polynomial 56,[241, 236, 7],⟨areaIndex (0,3,5),true,(68297/200000)⟩⟩,
   .regular ⟨.polynomial 98,[240, 235, 28],⟨areaIndex (0,4,7),true,(144889/500000)⟩⟩, .regular ⟨.polynomial 58,[234, 228, 28],⟨areaIndex (1,2,3),true,(471423/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[235, 19, 28],⟨areaIndex (1,2,4),true,(110287/200000)⟩⟩, .regular ⟨.polynomial 99,[91, 90, 220],⟨areaIndex (1,2,5),false,(663017/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[237, 228, 27],⟨areaIndex (1,2,7),true,(183929/500000)⟩⟩, .regular ⟨.polynomial 62,[15, 12, 207],⟨areaIndex (1,5,7),true,(448149/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(448149/1000000)⟩, ⟨areaIndex (1,2,7),true,(183929/500000)⟩, ⟨areaIndex (1,2,5),false,(663017/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(110287/200000)⟩, ⟨areaIndex (1,2,3),true,(471423/1000000)⟩, ⟨areaIndex (0,4,7),true,(144889/500000)⟩,
   ⟨areaIndex (0,3,5),true,(68297/200000)⟩, ⟨areaIndex (0,3,4),true,(37011/100000)⟩, ⟨areaIndex (0,2,3),true,(627957/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(47273/200000)⟩, ⟨areaIndex (0,3,6),true,(84473/200000)⟩, ⟨areaIndex (0,1,3),false,(314271/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 63,[17, 223, 213],⟨areaIndex (2,4,5),true,(25807/62500)⟩⟩, .regular ⟨.polynomial 65,[224, 26, 209],⟨areaIndex (2,5,7),true,(99149/250000)⟩⟩,
   .regular ⟨.polynomial 66,[225, 26, 208],⟨areaIndex (2,5,9),true,(453477/1000000)⟩⟩, .regular ⟨.polynomial 100,[37, 214, 208],⟨areaIndex (4,8,9),true,(144889/500000)⟩⟩,
   .support 67 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [5, 197] ⟨areaIndex (1,7,9),true,(223259/1000000)⟩, .regular ⟨.polynomial 101,[9],⟨areaIndex (1,2,5),true,(471423/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[5],⟨areaIndex (2,3,4),false,(36693/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[211, 246, 262, 48, 18, 207],⟨areaIndex (0,3,6),false,(140113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,1,4, false⟩,[212, 247, 263, 49, 65, 202],⟨areaIndex (1,4,6),false,(23077/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[213, 248, 264, 50, 17, 13],⟨areaIndex (2,3,6),true,(18731/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,5, false⟩,[214, 249, 265, 51, 53, 4],⟨areaIndex (2,5,6),true,(7791/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[215, 250, 266, 52, 29, 12],⟨areaIndex (2,6,7),true,(206743/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(206743/1000000)⟩, ⟨areaIndex (2,5,6),true,(7791/40000)⟩, ⟨areaIndex (2,3,6),true,(18731/62500)⟩,
   ⟨areaIndex (1,4,6),false,(23077/100000)⟩, ⟨areaIndex (0,3,6),false,(140113/250000)⟩, ⟨areaIndex (2,3,4),false,(36693/62500)⟩,
   ⟨areaIndex (1,2,5),true,(471423/1000000)⟩, ⟨areaIndex (1,7,9),true,(223259/1000000)⟩, ⟨areaIndex (4,8,9),true,(144889/500000)⟩,
   ⟨areaIndex (2,5,9),true,(453477/1000000)⟩, ⟨areaIndex (2,5,7),true,(99149/250000)⟩, ⟨areaIndex (2,4,5),true,(25807/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[216, 251, 267, 53, 17, 38, 238],⟨areaIndex (4,6,7),true,(95897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[217, 252, 268, 54, 257, 13, 11],⟨areaIndex (5,6,7),true,(362989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[218, 253, 269, 55, 257, 30, 237],⟨areaIndex (5,6,8),true,(55009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[219, 254, 270, 56, 42, 10, 82],⟨areaIndex (6,7,9),true,(161523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[27, 248, 265, 87, 220, 211],⟨areaIndex (1,2,7),false,(506759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[28, 249, 266, 88, 275, 208],⟨areaIndex (1,5,7),false,(339731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[29, 250, 267, 89, 26, 22],⟨areaIndex (2,3,7),true,(32533/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[30, 251, 268, 90, 62, 13, 128],⟨areaIndex (2,5,7),false,(532881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[31, 252, 269, 91, 27, 255],⟨areaIndex (3,4,7),true,(130939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[223, 252, 267, 89, 57, 24],⟨areaIndex (2,4,8),true,(228493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[224, 253, 268, 90, 40, 23, 248],⟨areaIndex (2,7,8),true,(212363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[225, 254, 269, 91, 30, 258],⟨areaIndex (3,4,8),true,(92271/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(92271/500000)⟩, ⟨areaIndex (2,7,8),true,(212363/1000000)⟩, ⟨areaIndex (2,4,8),true,(228493/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(130939/1000000)⟩, ⟨areaIndex (2,5,7),false,(532881/1000000)⟩, ⟨areaIndex (2,3,7),true,(32533/200000)⟩,
   ⟨areaIndex (1,5,7),false,(339731/500000)⟩, ⟨areaIndex (1,2,7),false,(506759/1000000)⟩, ⟨areaIndex (6,7,9),true,(161523/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(55009/500000)⟩, ⟨areaIndex (5,6,7),true,(362989/1000000)⟩, ⟨areaIndex (4,6,7),true,(95897/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,3), 7,0,2, true⟩,[16, 241, 33, 273, 224, 279],⟨areaIndex (0,2,7),false,(278101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[17, 242, 34, 274, 31, 244],⟨areaIndex (3,5,7),true,(6873/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,6,9, true⟩,[132, 107, 95, 272, 105, 207],⟨areaIndex (6,8,9),false,(425797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,1, false⟩,[222, 17, 260, 266, 39, 85],⟨areaIndex (0,1,6),true,(111993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,4, true⟩,[223, 18, 261, 267, 85, 64, 35],⟨areaIndex (0,4,6),true,(188773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[224, 19, 262, 268, 260, 7, 5],⟨areaIndex (4,6,8),true,(6279/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[224, 62, 53, 269, 220, 216],⟨areaIndex (4,5,6),false,(489203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,5, true⟩,[33, 20, 61, 270, 222, 140],⟨areaIndex (3,5,6),false,(412829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[15, 20, 262, 271, 290, 75, 276],⟨areaIndex (0,5,6),true,(6187/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,5,7, false⟩,[16, 21, 263, 272, 15, 13],⟨areaIndex (5,6,7),false,(131967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[224, 247, 50, 265, 264, 21, 20],⟨areaIndex (6,7,8),true,(43743/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[224, 246, 30, 61, 237, 236],⟨areaIndex (0,1,7),false,(435971/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(435971/1000000)⟩, ⟨areaIndex (6,7,8),true,(43743/250000)⟩, ⟨areaIndex (5,6,7),false,(131967/250000)⟩,
   ⟨areaIndex (0,5,6),true,(6187/40000)⟩, ⟨areaIndex (3,5,6),false,(412829/500000)⟩, ⟨areaIndex (4,5,6),false,(489203/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(6279/50000)⟩, ⟨areaIndex (0,4,6),true,(188773/500000)⟩, ⟨areaIndex (0,1,6),true,(111993/1000000)⟩,
   ⟨areaIndex (6,8,9),false,(425797/1000000)⟩, ⟨areaIndex (3,5,7),true,(6873/40000)⟩, ⟨areaIndex (0,2,7),false,(278101/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[29, 15, 262, 17, 48, 94, 93],⟨areaIndex (0,1,7),true,(339509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[146, 11, 35, 18, 292, 47, 4],⟨areaIndex (0,6,7),true,(248079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[18, 246, 15, 261, 50, 296, 1],⟨areaIndex (0,1,8),true,(17143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[19, 247, 16, 262, 38, 67],⟨areaIndex (4,5,8),true,(4891/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,2,9, false⟩,[8, 26, 257, 14, 267, 37, 261],⟨areaIndex (2,7,9),true,(133603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,4,9, false⟩,[10, 26, 11, 1, 223, 222],⟨areaIndex (4,8,9),false,(464939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[223, 26, 253, 29, 12, 38],⟨areaIndex (4,7,8),true,(114769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[224, 27, 254, 30, 224],⟨areaIndex (6,7,9),false,(15061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[2, 249, 255, 1, 289, 64],⟨areaIndex (0,7,9),true,(168821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,5, false⟩,[11, 10, 253, 30, 264, 19],⟨areaIndex (3,5,8),true,(494/3125)⟩⟩,
   .regular ⟨.polynomial 0,[18, 301, 285],⟨areaIndex (0,1,2),true,(297993/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 296, 279],⟨areaIndex (0,1,3),true,(525509/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(525509/1000000)⟩, ⟨areaIndex (0,1,2),true,(297993/1000000)⟩, ⟨areaIndex (3,5,8),true,(494/3125)⟩,
   ⟨areaIndex (0,7,9),true,(168821/1000000)⟩, ⟨areaIndex (6,7,9),false,(15061/50000)⟩, ⟨areaIndex (4,7,8),true,(114769/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(464939/1000000)⟩, ⟨areaIndex (2,7,9),true,(133603/1000000)⟩, ⟨areaIndex (4,5,8),true,(4891/50000)⟩,
   ⟨areaIndex (0,1,8),true,(17143/100000)⟩, ⟨areaIndex (0,6,7),true,(248079/1000000)⟩, ⟨areaIndex (0,1,7),true,(339509/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 71,[9, 294, 279],⟨areaIndex (0,1,4),true,(35743/100000)⟩⟩, .regular ⟨.polynomial 102,[67, 298, 30],⟨areaIndex (0,2,3),true,(129241/200000)⟩⟩,
   .regular ⟨.polynomial 72,[298, 296, 26],⟨areaIndex (0,3,4),true,(185271/500000)⟩⟩, .regular ⟨.polynomial 73,[299, 294, 5],⟨areaIndex (0,3,5),true,(4301/12500)⟩⟩,
   .regular ⟨.polynomial 74,[301, 14, 269],⟨areaIndex (0,3,6),true,(434079/1000000)⟩⟩, .regular ⟨.polynomial 75,[302, 8, 268],⟨areaIndex (0,3,9),true,(354821/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[300, 295, 11],⟨areaIndex (0,4,7),true,(300769/1000000)⟩⟩, .regular ⟨.polynomial 79,[294, 285, 43],⟨areaIndex (1,2,7),true,(392743/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[282, 15, 267],⟨areaIndex (2,4,9),true,(319603/1000000)⟩⟩, .regular ⟨.polynomial 81,[280, 34, 265],⟨areaIndex (2,5,7),true,(398363/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[32, 273, 265],⟨areaIndex (3,5,9),true,(14313/40000)⟩⟩, .regular ⟨.polynomial 104,[16, 270, 264],⟨areaIndex (4,8,9),true,(300769/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(300769/1000000)⟩, ⟨areaIndex (3,5,9),true,(14313/40000)⟩, ⟨areaIndex (2,5,7),true,(398363/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(319603/1000000)⟩, ⟨areaIndex (1,2,7),true,(392743/1000000)⟩, ⟨areaIndex (0,4,7),true,(300769/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(354821/1000000)⟩, ⟨areaIndex (0,3,6),true,(434079/1000000)⟩, ⟨areaIndex (0,3,5),true,(4301/12500)⟩,
   ⟨areaIndex (0,3,4),true,(185271/500000)⟩, ⟨areaIndex (0,2,3),true,(129241/200000)⟩, ⟨areaIndex (0,1,4),true,(35743/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 83,[45, 268, 25],⟨areaIndex (5,6,7),true,(37799/100000)⟩⟩, .regular ⟨.polynomial 5,[14, 306, 12, 76, 260],⟨areaIndex (0,1,9),true,(355357/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 306, 320, 80, 26],⟨areaIndex (0,2,5),true,(274009/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 296, 15, 302, 258],⟨areaIndex (0,1,6),true,(118177/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 297, 16, 303, 243],⟨areaIndex (1,2,3),true,(493613/1000000)⟩⟩, .regular ⟨.polynomial 105,[2, 304, 320, 59, 269],⟨areaIndex (2,5,6),true,(25401/125000)⟩⟩,
   .regular ⟨.polynomial 14,[321, 10, 84, 305, 270],⟨areaIndex (2,6,7),true,(213527/1000000)⟩⟩, .regular ⟨.polynomial 106,[17, 299, 316, 2, 78],⟨areaIndex (2,3,7),true,(168649/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 300, 317, 303, 79],⟨areaIndex (3,4,7),true,(131003/1000000)⟩⟩, .regular ⟨.polynomial 16,[17, 286, 318, 288, 61],⟨areaIndex (3,5,7),true,(5383/31250)⟩⟩,
   .regular ⟨.polynomial 20,[21, 13, 315, 73, 259],⟨areaIndex (0,2,4),true,(302473/500000)⟩⟩, .regular ⟨.polynomial 20,[22, 14, 316, 74, 270],⟨areaIndex (1,4,9),true,(598729/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(598729/1000000)⟩, ⟨areaIndex (0,2,4),true,(302473/500000)⟩, ⟨areaIndex (3,5,7),true,(5383/31250)⟩,
   ⟨areaIndex (3,4,7),true,(131003/1000000)⟩, ⟨areaIndex (2,3,7),true,(168649/1000000)⟩, ⟨areaIndex (2,6,7),true,(213527/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(25401/125000)⟩, ⟨areaIndex (1,2,3),true,(493613/1000000)⟩, ⟨areaIndex (0,1,6),true,(118177/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(274009/1000000)⟩, ⟨areaIndex (0,1,9),true,(355357/1000000)⟩, ⟨areaIndex (5,6,7),true,(37799/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[21, 303, 318, 307, 274],⟨areaIndex (3,4,8),true,(23079/125000)⟩⟩, .regular ⟨.polynomial 107,[60, 13, 43, 284, 254],⟨areaIndex (4,7,8),true,(59183/500000)⟩⟩,
   .regular ⟨.polynomial 108,[11, 282, 318, 297, 54],⟨areaIndex (0,5,8),true,(1508/15625)⟩⟩, .regular ⟨.polynomial 24,[330, 308, 22, 314, 254],⟨areaIndex (2,3,6),true,(63187/200000)⟩⟩,
   .regular ⟨.polynomial 86,[331, 99, 47, 315, 255],⟨areaIndex (2,4,6),true,(319997/1000000)⟩⟩, .regular ⟨.polynomial 26,[316, 296, 310, 11, 254],⟨areaIndex (1,5,6),true,(22573/125000)⟩⟩,
   .regular ⟨.polynomial 88,[65, 285, 289, 17, 34],⟨areaIndex (4,5,7),true,(175917/1000000)⟩⟩, .regular ⟨.polynomial 109,[49, 285, 19, 64, 52],⟨areaIndex (4,5,8),true,(105141/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[83, 329, 306, 32, 24, 29, 280],⟨areaIndex (1,4,7),true,(143577/500000)⟩⟩, .regular ⟨.polynomial 110,[75, 330, 23, 33, 25, 29, 281],⟨areaIndex (1,5,7),true,(453869/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 313, 290, 85, 305, 1, 272],⟨areaIndex (2,7,8),true,(233039/1000000)⟩⟩, .regular ⟨.polynomial 34,[306, 11, 289, 86, 80, 314, 273],⟨areaIndex (2,8,9),true,(151061/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(151061/500000)⟩, ⟨areaIndex (2,7,8),true,(233039/1000000)⟩, ⟨areaIndex (1,5,7),true,(453869/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(143577/500000)⟩, ⟨areaIndex (4,5,8),true,(105141/1000000)⟩, ⟨areaIndex (4,5,7),true,(175917/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(22573/125000)⟩, ⟨areaIndex (2,4,6),true,(319997/1000000)⟩, ⟨areaIndex (2,3,6),true,(63187/200000)⟩,
   ⟨areaIndex (0,5,8),true,(1508/15625)⟩, ⟨areaIndex (4,7,8),true,(59183/500000)⟩, ⟨areaIndex (3,4,8),true,(23079/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[13, 314, 310, 20, 29, 323, 59],⟨areaIndex (1,4,6),true,(107/625)⟩⟩, .regular ⟨.polynomial 111,[26, 29, 82, 317, 312, 3, 194],⟨areaIndex (1,7,9),true,(123989/500000)⟩⟩,
   .regular ⟨.polynomial 90,[334, 83, 300, 23, 32, 309, 195],⟨areaIndex (0,8,9),true,(83583/500000)⟩⟩, .regular ⟨.polynomial 42,[38, 46, 332, 31, 25, 313, 62],⟨areaIndex (1,4,9),true,(317659/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 47, 333, 32, 26, 314, 277],⟨areaIndex (0,2,7),true,(215087/500000)⟩⟩, .regular ⟨.polynomial 45,[42, 15, 33, 335, 0, 320, 53],⟨areaIndex (2,4,8),true,(256447/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[43, 298, 34, 15, 53, 313, 65],⟨areaIndex (1,5,8),true,(87371/500000)⟩⟩, .regular ⟨.polynomial 48,[44, 297, 327, 16, 29, 314, 184],⟨areaIndex (0,2,9),true,(259859/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[44, 300, 324, 17, 341, 1, 56],⟨areaIndex (3,5,8),true,(169963/1000000)⟩⟩, .regular ⟨.polynomial 94,[46, 309, 28, 334, 45, 10, 293],⟨areaIndex (1,7,8),true,(114591/500000)⟩⟩,
   .regular ⟨.polynomial 95,[30, 349, 333],⟨areaIndex (0,1,2),true,(304177/1000000)⟩⟩, .regular ⟨.polynomial 96,[274, 87, 328],⟨areaIndex (0,1,3),false,(124521/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(124521/200000)⟩, ⟨areaIndex (0,1,2),true,(304177/1000000)⟩, ⟨areaIndex (1,7,8),true,(114591/500000)⟩,
   ⟨areaIndex (3,5,8),true,(169963/1000000)⟩, ⟨areaIndex (0,2,9),true,(259859/1000000)⟩, ⟨areaIndex (1,5,8),true,(87371/500000)⟩,
   ⟨areaIndex (2,4,8),true,(256447/1000000)⟩, ⟨areaIndex (0,2,7),true,(215087/500000)⟩, ⟨areaIndex (1,4,9),true,(317659/500000)⟩,
   ⟨areaIndex (0,8,9),true,(83583/500000)⟩, ⟨areaIndex (1,7,9),true,(123989/500000)⟩, ⟨areaIndex (1,4,6),true,(107/625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 96,[48, 275, 329],⟨areaIndex (0,3,6),true,(115839/250000)⟩⟩, .regular ⟨.polynomial 97,[276, 60, 327],⟨areaIndex (0,6,7),true,(69339/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 347, 30],⟨areaIndex (0,2,3),true,(691823/1000000)⟩⟩, .regular ⟨.polynomial 112,[2, 205, 283],⟨areaIndex (0,3,4),false,(33221/50000)⟩⟩,
   .regular ⟨.polynomial 55,[348, 346, 27],⟨areaIndex (0,3,4),true,(46329/125000)⟩⟩, .regular ⟨.polynomial 56,[349, 26, 8],⟨areaIndex (0,3,5),true,(14379/40000)⟩⟩,
   .regular ⟨.polynomial 98,[348, 343, 28],⟨areaIndex (0,4,7),true,(152183/500000)⟩⟩, .regular ⟨.polynomial 113,[28, 344, 311],⟨areaIndex (0,5,7),true,(17657/62500)⟩⟩,
   .regular ⟨.polynomial 58,[343, 337, 28],⟨areaIndex (1,2,3),true,(100387/200000)⟩⟩, .regular ⟨.polynomial 59,[344, 20, 28],⟨areaIndex (1,2,4),true,(584197/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[345, 336, 39],⟨areaIndex (1,2,7),true,(399527/1000000)⟩⟩, .regular ⟨.polynomial 114,[340, 98, 291],⟨areaIndex (1,3,4),false,(383253/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(383253/500000)⟩, ⟨areaIndex (1,2,7),true,(399527/1000000)⟩, ⟨areaIndex (1,2,4),true,(584197/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(100387/200000)⟩, ⟨areaIndex (0,5,7),true,(17657/62500)⟩, ⟨areaIndex (0,4,7),true,(152183/500000)⟩,
   ⟨areaIndex (0,3,5),true,(14379/40000)⟩, ⟨areaIndex (0,3,4),true,(46329/125000)⟩, ⟨areaIndex (0,3,4),false,(33221/50000)⟩,
   ⟨areaIndex (0,2,3),true,(691823/1000000)⟩, ⟨areaIndex (0,6,7),true,(69339/250000)⟩, ⟨areaIndex (0,3,6),true,(115839/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 115,[298, 339, 17],⟨areaIndex (4,5,8),false,(112947/500000)⟩⟩, .regular ⟨.polynomial 116,[28, 298, 320],⟨areaIndex (1,7,9),false,(220647/500000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 16, 318],⟨areaIndex (1,5,7),true,(124231/250000)⟩⟩, .regular ⟨.polynomial 117,[43, 337, 42],⟨areaIndex (2,3,4),true,(98163/250000)⟩⟩,
   .regular ⟨.polynomial 118,[44, 54, 42],⟨areaIndex (2,3,5),true,(184817/250000)⟩⟩, .regular ⟨.polynomial 63,[23, 336, 33],⟨areaIndex (2,4,5),true,(113647/250000)⟩⟩,
   .regular ⟨.polynomial 65,[337, 31, 322],⟨areaIndex (2,5,7),true,(419039/1000000)⟩⟩, .regular ⟨.polynomial 66,[338, 31, 321],⟨areaIndex (2,5,9),true,(244061/500000)⟩⟩,
   .regular ⟨.polynomial 119,[36, 86, 101],⟨areaIndex (4,5,6),true,(340739/1000000)⟩⟩, .regular ⟨.polynomial 120,[38, 328, 324],⟨areaIndex (4,5,9),true,(361917/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[9, 76, 324],⟨areaIndex (4,5,9),false,(597833/1000000)⟩⟩, .regular ⟨.polynomial 100,[45, 330, 324],⟨areaIndex (4,8,9),true,(152183/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(152183/500000)⟩, ⟨areaIndex (4,5,9),false,(597833/1000000)⟩, ⟨areaIndex (4,5,9),true,(361917/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(340739/1000000)⟩, ⟨areaIndex (2,5,9),true,(244061/500000)⟩, ⟨areaIndex (2,5,7),true,(419039/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(113647/250000)⟩, ⟨areaIndex (2,3,5),true,(184817/250000)⟩, ⟨areaIndex (2,3,4),true,(98163/250000)⟩,
   ⟨areaIndex (1,5,7),true,(124231/250000)⟩, ⟨areaIndex (1,7,9),false,(220647/500000)⟩, ⟨areaIndex (4,5,8),false,(112947/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 101,[15],⟨areaIndex (1,2,5),true,(100387/200000)⟩⟩, .regular ⟨.polynomial 68,[8],⟨areaIndex (3,4,5),false,(65183/250000)⟩⟩,
   .regular ⟨.polynomial 69,[10],⟨areaIndex (2,4,5),false,(151837/250000)⟩⟩, .regular ⟨.polynomial 69,[9],⟨areaIndex (2,3,4),false,(136353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[328, 363, 379, 60, 28, 324],⟨areaIndex (0,3,6),false,(279417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,1,4, false⟩,[329, 364, 380, 61, 76, 319],⟨areaIndex (1,4,6),false,(28439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[330, 365, 381, 62, 27, 21],⟨areaIndex (2,3,6),true,(20339/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, false⟩,[331, 366, 382, 63, 56, 21],⟨areaIndex (2,4,6),true,(162083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,5, false⟩,[332, 367, 383, 64, 65, 7],⟨areaIndex (2,5,6),true,(105763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[333, 368, 384, 65, 40, 22],⟨areaIndex (2,6,7),true,(11309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[334, 369, 385, 66, 27, 49, 356],⟨areaIndex (4,6,7),true,(101773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[335, 370, 386, 67, 27, 20, 16],⟨areaIndex (5,6,7),true,(77651/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(77651/200000)⟩, ⟨areaIndex (4,6,7),true,(101773/500000)⟩, ⟨areaIndex (2,6,7),true,(11309/50000)⟩,
   ⟨areaIndex (2,5,6),true,(105763/500000)⟩, ⟨areaIndex (2,4,6),true,(162083/500000)⟩, ⟨areaIndex (2,3,6),true,(20339/62500)⟩,
   ⟨areaIndex (1,4,6),false,(28439/125000)⟩, ⟨areaIndex (0,3,6),false,(279417/500000)⟩, ⟨areaIndex (2,3,4),false,(136353/250000)⟩,
   ⟨areaIndex (2,4,5),false,(151837/250000)⟩, ⟨areaIndex (3,4,5),false,(65183/250000)⟩, ⟨areaIndex (1,2,5),true,(100387/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[336, 371, 387, 68, 57, 41, 355],⟨areaIndex (5,6,8),true,(1453/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[337, 372, 388, 69, 88, 47, 92],⟨areaIndex (6,7,9),true,(87191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[38, 366, 383, 97, 39, 334],⟨areaIndex (0,2,7),false,(34659/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[39, 367, 384, 98, 339, 330],⟨areaIndex (1,2,7),false,(126353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[40, 368, 385, 99, 37, 31],⟨areaIndex (2,3,7),true,(89157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[41, 369, 386, 100, 74, 16, 246],⟨areaIndex (2,5,7),false,(260067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[42, 370, 387, 101, 37, 373],⟨areaIndex (3,4,7),true,(66133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[341, 370, 385, 100, 38, 374],⟨areaIndex (3,4,8),true,(184651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[40, 0, 386, 388, 45, 35, 34],⟨areaIndex (1,2,8),true,(92763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[16, 358, 43, 390, 39, 360],⟨areaIndex (3,5,7),true,(175317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,4, true⟩,[337, 15, 375, 381, 93, 71, 41],⟨areaIndex (0,4,6),true,(98711/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[338, 16, 376, 382, 374, 53, 3],⟨areaIndex (4,6,8),true,(16201/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(16201/125000)⟩, ⟨areaIndex (0,4,6),true,(98711/250000)⟩, ⟨areaIndex (3,5,7),true,(175317/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(92763/250000)⟩, ⟨areaIndex (3,4,8),true,(184651/1000000)⟩, ⟨areaIndex (3,4,7),true,(66133/500000)⟩,
   ⟨areaIndex (2,5,7),false,(260067/500000)⟩, ⟨areaIndex (2,3,7),true,(89157/500000)⟩, ⟨areaIndex (1,2,7),false,(126353/250000)⟩,
   ⟨areaIndex (0,2,7),false,(34659/62500)⟩, ⟨areaIndex (6,7,9),true,(87191/500000)⟩, ⟨areaIndex (5,6,8),true,(1453/12500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,0,1, false⟩,[338, 16, 59, 383, 49, 95],⟨areaIndex (0,1,6),true,(23881/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,9, false⟩,[339, 17, 60, 384, 346, 343, 390],⟨areaIndex (0,6,9),false,(371829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,4, true⟩,[340, 18, 61, 385, 38, 22],⟨areaIndex (3,4,6),false,(613763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[341, 19, 62, 386, 337, 24],⟨areaIndex (4,5,6),false,(238353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,5, true⟩,[150, 19, 70, 387, 339, 257],⟨areaIndex (3,5,6),false,(825347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[13, 19, 379, 388, 407, 86, 45],⟨areaIndex (0,5,6),true,(80589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,2,4, true⟩,[14, 20, 380, 389, 344, 376],⟨areaIndex (2,4,6),false,(434443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[341, 71, 60, 382, 381, 20, 19],⟨areaIndex (6,7,8),true,(187757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[341, 363, 66, 71, 354, 353],⟨areaIndex (0,1,7),false,(43399/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[29, 14, 379, 16, 58, 105, 104],⟨areaIndex (0,1,7),true,(359327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[263, 12, 39, 17, 409, 57, 4],⟨areaIndex (0,6,7),true,(27751/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[264, 13, 40, 18, 382, 39],⟨areaIndex (2,7,9),true,(13893/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(13893/100000)⟩, ⟨areaIndex (0,6,7),true,(27751/100000)⟩, ⟨areaIndex (0,1,7),true,(359327/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(43399/100000)⟩, ⟨areaIndex (6,7,8),true,(187757/1000000)⟩, ⟨areaIndex (2,4,6),false,(434443/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(80589/500000)⟩, ⟨areaIndex (3,5,6),false,(825347/1000000)⟩, ⟨areaIndex (4,5,6),false,(238353/500000)⟩,
   ⟨areaIndex (3,4,6),false,(613763/1000000)⟩, ⟨areaIndex (0,6,9),false,(371829/1000000)⟩, ⟨areaIndex (0,1,6),true,(23881/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[18, 364, 73, 379, 61, 414, 2],⟨areaIndex (0,1,8),true,(178377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[19, 365, 74, 380, 94, 53],⟨areaIndex (0,5,8),true,(19901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[20, 366, 75, 381, 35, 384],⟨areaIndex (2,4,8),false,(93383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[21, 367, 76, 382, 45, 80],⟨areaIndex (4,5,8),true,(56367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 7,4,5, true⟩,[11, 28, 377, 18, 38, 12],⟨areaIndex (4,5,7),false,(160697/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,4,9, false⟩,[13, 28, 17, 1, 42, 342],⟨areaIndex (4,8,9),false,(449263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,4,5, false⟩,[343, 28, 373, 31, 45, 44],⟨areaIndex (4,5,7),true,(179783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[344, 29, 374, 32, 19, 43],⟨areaIndex (4,7,8),true,(126287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[345, 30, 375, 33, 345],⟨areaIndex (6,7,9),false,(72367/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[3, 370, 376, 1, 410, 78],⟨areaIndex (0,7,9),true,(89133/500000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 421, 405],⟨areaIndex (0,1,2),true,(61081/200000)⟩⟩, .regular ⟨.polynomial 1,[13, 416, 399],⟨areaIndex (0,1,3),true,(545327/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(545327/1000000)⟩, ⟨areaIndex (0,1,2),true,(61081/200000)⟩, ⟨areaIndex (0,7,9),true,(89133/500000)⟩,
   ⟨areaIndex (6,7,9),false,(72367/250000)⟩, ⟨areaIndex (4,7,8),true,(126287/1000000)⟩, ⟨areaIndex (4,5,7),true,(179783/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(449263/1000000)⟩, ⟨areaIndex (4,5,7),false,(160697/500000)⟩, ⟨areaIndex (4,5,8),true,(56367/500000)⟩,
   ⟨areaIndex (2,4,8),false,(93383/250000)⟩, ⟨areaIndex (0,5,8),true,(19901/200000)⟩, ⟨areaIndex (0,1,8),true,(178377/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 71,[11, 414, 399],⟨areaIndex (0,1,4),true,(364377/1000000)⟩⟩, .regular ⟨.polynomial 102,[80, 418, 32],⟨areaIndex (0,2,3),true,(43843/62500)⟩⟩,
   .regular ⟨.polynomial 72,[418, 416, 30],⟨areaIndex (0,3,4),true,(370651/1000000)⟩⟩, .regular ⟨.polynomial 74,[420, 16, 388],⟨areaIndex (0,3,6),true,(46351/100000)⟩⟩,
   .regular ⟨.polynomial 77,[418, 413, 8],⟨areaIndex (0,4,7),true,(312287/1000000)⟩⟩, .regular ⟨.polynomial 122,[15, 414, 381],⟨areaIndex (0,5,7),true,(57101/200000)⟩⟩,
   .regular ⟨.polynomial 2,[413, 407, 47],⟨areaIndex (1,2,3),true,(7991/15625)⟩⟩, .regular ⟨.polynomial 78,[414, 90, 47],⟨areaIndex (1,2,4),true,(294183/500000)⟩⟩,
   .regular ⟨.polynomial 79,[415, 406, 46],⟨areaIndex (1,2,7),true,(20609/50000)⟩⟩, .regular ⟨.polynomial 123,[40, 94, 393],⟨areaIndex (2,3,8),true,(504353/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[88, 401, 18],⟨areaIndex (2,4,5),true,(462181/1000000)⟩⟩, .regular ⟨.polynomial 80,[405, 23, 390],⟨areaIndex (2,4,9),true,(32493/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(32493/100000)⟩, ⟨areaIndex (2,4,5),true,(462181/1000000)⟩, ⟨areaIndex (2,3,8),true,(504353/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20609/50000)⟩, ⟨areaIndex (1,2,4),true,(294183/500000)⟩, ⟨areaIndex (1,2,3),true,(7991/15625)⟩,
   ⟨areaIndex (0,5,7),true,(57101/200000)⟩, ⟨areaIndex (0,4,7),true,(312287/1000000)⟩, ⟨areaIndex (0,3,6),true,(46351/100000)⟩,
   ⟨areaIndex (0,3,4),true,(370651/1000000)⟩, ⟨areaIndex (0,2,3),true,(43843/62500)⟩, ⟨areaIndex (0,1,4),true,(364377/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 124,[41, 397, 49],⟨areaIndex (3,4,6),true,(107203/250000)⟩⟩, .regular ⟨.polynomial 125,[21, 37, 48],⟨areaIndex (4,5,6),true,(179291/500000)⟩⟩,
   .regular ⟨.polynomial 126,[19, 393, 389],⟨areaIndex (4,5,9),true,(365783/1000000)⟩⟩, .regular ⟨.polynomial 104,[19, 394, 388],⟨areaIndex (4,8,9),true,(312287/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[51, 392, 32],⟨areaIndex (5,6,7),true,(396997/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 430, 16, 93, 384],⟨areaIndex (0,1,9),true,(369453/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 12, 444, 97, 33],⟨areaIndex (0,2,5),true,(36637/125000)⟩⟩, .regular ⟨.polynomial 127,[20, 417, 33, 426, 51],⟨areaIndex (0,1,6),true,(30579/250000)⟩⟩,
   .regular ⟨.polynomial 14,[443, 11, 99, 427, 392],⟨areaIndex (2,6,7),true,(22963/100000)⟩⟩, .regular ⟨.polynomial 106,[19, 421, 438, 14, 93],⟨areaIndex (2,3,7),true,(7247/40000)⟩⟩,
   .regular ⟨.polynomial 128,[19, 407, 439, 9, 65],⟨areaIndex (3,4,7),true,(33261/250000)⟩⟩, .regular ⟨.polynomial 20,[22, 11, 436, 15, 380],⟨areaIndex (0,2,4),true,(641213/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(641213/1000000)⟩, ⟨areaIndex (3,4,7),true,(33261/250000)⟩, ⟨areaIndex (2,3,7),true,(7247/40000)⟩,
   ⟨areaIndex (2,6,7),true,(22963/100000)⟩, ⟨areaIndex (0,1,6),true,(30579/250000)⟩, ⟨areaIndex (0,2,5),true,(36637/125000)⟩,
   ⟨areaIndex (0,1,9),true,(369453/1000000)⟩, ⟨areaIndex (5,6,7),true,(396997/1000000)⟩, ⟨areaIndex (4,8,9),true,(312287/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(365783/1000000)⟩, ⟨areaIndex (4,5,6),true,(179291/500000)⟩, ⟨areaIndex (3,4,6),true,(107203/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[21, 423, 438, 427, 394],⟨areaIndex (3,4,8),true,(36931/200000)⟩⟩, .regular ⟨.polynomial 129,[11, 404, 10, 62, 374],⟨areaIndex (4,5,7),true,(183957/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[63, 10, 50, 405, 375],⟨areaIndex (4,7,8),true,(64519/500000)⟩⟩, .regular ⟨.polynomial 108,[8, 403, 21, 418, 57],⟨areaIndex (0,5,8),true,(103453/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[17, 404, 419, 2, 58],⟨areaIndex (4,5,8),true,(115529/1000000)⟩⟩, .regular ⟨.polynomial 24,[452, 430, 25, 436, 376],⟨areaIndex (2,3,6),true,(41697/125000)⟩⟩,
   .regular ⟨.polynomial 86,[453, 113, 55, 437, 377],⟨areaIndex (2,4,6),true,(339291/1000000)⟩⟩, .regular ⟨.polynomial 131,[425, 406, 84, 410, 38],⟨areaIndex (2,7,9),true,(29633/200000)⟩⟩,
   .regular ⟨.polynomial 88,[69, 407, 411, 15, 35],⟨areaIndex (4,5,7),true,(192941/1000000)⟩⟩, .regular ⟨.polynomial 30,[25, 450, 427, 33, 24, 30, 401],⟨areaIndex (1,4,7),true,(301793/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 433, 410, 26, 425, 0, 392],⟨areaIndex (2,7,8),true,(4933/20000)⟩⟩, .regular ⟨.polynomial 34,[426, 115, 409, 27, 87, 434, 393],⟨areaIndex (2,8,9),true,(129/400)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(129/400)⟩, ⟨areaIndex (2,7,8),true,(4933/20000)⟩, ⟨areaIndex (1,4,7),true,(301793/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(192941/1000000)⟩, ⟨areaIndex (2,7,9),true,(29633/200000)⟩, ⟨areaIndex (2,4,6),true,(339291/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(41697/125000)⟩, ⟨areaIndex (4,5,8),true,(115529/1000000)⟩, ⟨areaIndex (0,5,8),true,(103453/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64519/500000)⟩, ⟨areaIndex (4,5,7),true,(183957/1000000)⟩, ⟨areaIndex (3,4,8),true,(36931/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[12, 434, 430, 16, 31, 443, 69],⟨areaIndex (1,4,6),true,(9021/50000)⟩⟩, .regular ⟨.polynomial 41,[406, 54, 117, 460, 450, 444, 36],⟨areaIndex (2,6,9),false,(270941/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 6, 451, 29, 20, 432, 71],⟨areaIndex (1,4,9),true,(675149/1000000)⟩⟩, .regular ⟨.polynomial 42,[38, 7, 452, 30, 21, 433, 396],⟨areaIndex (0,2,7),true,(22789/50000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 13, 31, 454, 0, 439, 55],⟨areaIndex (2,4,8),true,(276801/1000000)⟩⟩, .regular ⟨.polynomial 92,[42, 417, 32, 13, 55, 432, 74],⟨areaIndex (1,5,8),true,(188373/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[42, 418, 442, 14, 459, 0, 57],⟨areaIndex (3,5,8),true,(89697/500000)⟩⟩, .regular ⟨.polynomial 94,[44, 427, 36, 452, 43, 8, 411],⟨areaIndex (1,7,8),true,(245997/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[36, 417, 443, 12, 71, 423, 53],⟨areaIndex (1,7,9),true,(3447/12500)⟩⟩, .regular ⟨.polynomial 95,[25, 468, 452],⟨areaIndex (0,1,2),true,(77079/250000)⟩⟩,
   .regular ⟨.polynomial 96,[393, 89, 447],⟨areaIndex (0,1,3),false,(620987/1000000)⟩⟩, .regular ⟨.polynomial 96,[47, 394, 448],⟨areaIndex (0,3,6),true,(241587/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(241587/500000)⟩, ⟨areaIndex (0,1,3),false,(620987/1000000)⟩, ⟨areaIndex (0,1,2),true,(77079/250000)⟩,
   ⟨areaIndex (1,7,9),true,(3447/12500)⟩, ⟨areaIndex (1,7,8),true,(245997/1000000)⟩, ⟨areaIndex (3,5,8),true,(89697/500000)⟩,
   ⟨areaIndex (1,5,8),true,(188373/1000000)⟩, ⟨areaIndex (2,4,8),true,(276801/1000000)⟩, ⟨areaIndex (0,2,7),true,(22789/50000)⟩,
   ⟨areaIndex (1,4,9),true,(675149/1000000)⟩, ⟨areaIndex (2,6,9),false,(270941/1000000)⟩, ⟨areaIndex (1,4,6),true,(9021/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 97,[395, 62, 446],⟨areaIndex (0,6,7),true,(148587/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 466, 27],⟨areaIndex (0,2,3),true,(145991/200000)⟩⟩,
   .regular ⟨.polynomial 133,[473, 72, 12],⟨areaIndex (0,2,9),false,(54977/100000)⟩⟩, .regular ⟨.polynomial 112,[3, 325, 72],⟨areaIndex (0,3,4),false,(629629/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[468, 466, 27],⟨areaIndex (0,3,4),true,(74131/200000)⟩⟩, .regular ⟨.polynomial 56,[469, 25, 10],⟨areaIndex (0,3,5),true,(375847/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[468, 463, 27],⟨areaIndex (0,4,7),true,(157519/500000)⟩⟩, .regular ⟨.polynomial 113,[27, 464, 431],⟨areaIndex (0,5,7),true,(289453/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[463, 457, 26],⟨areaIndex (1,2,3),true,(64947/125000)⟩⟩, .regular ⟨.polynomial 59,[464, 20, 26],⟨areaIndex (1,2,4),true,(612711/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[465, 456, 37],⟨areaIndex (1,2,7),true,(41563/100000)⟩⟩, .regular ⟨.polynomial 134,[0, 117, 27],⟨areaIndex (1,2,9),true,(122501/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(122501/1000000)⟩, ⟨areaIndex (1,2,7),true,(41563/100000)⟩, ⟨areaIndex (1,2,4),true,(612711/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64947/125000)⟩, ⟨areaIndex (0,5,7),true,(289453/1000000)⟩, ⟨areaIndex (0,4,7),true,(157519/500000)⟩,
   ⟨areaIndex (0,3,5),true,(375847/1000000)⟩, ⟨areaIndex (0,3,4),true,(74131/200000)⟩, ⟨areaIndex (0,3,4),false,(629629/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(54977/100000)⟩, ⟨areaIndex (0,2,3),true,(145991/200000)⟩, ⟨areaIndex (0,6,7),true,(148587/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 114,[461, 102, 81],⟨areaIndex (1,3,4),false,(29931/40000)⟩⟩, .regular ⟨.polynomial 135,[461, 27, 38],⟨areaIndex (1,3,4),true,(527837/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[462, 18, 446],⟨areaIndex (1,3,8),true,(431997/1000000)⟩⟩, .regular ⟨.polynomial 116,[29, 420, 442],⟨areaIndex (1,7,9),false,(85331/200000)⟩⟩,
   .regular ⟨.polynomial 62,[22, 20, 440],⟨areaIndex (1,5,7),true,(52737/100000)⟩⟩, .regular ⟨.polynomial 117,[43, 459, 42],⟨areaIndex (2,3,4),true,(407219/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[56, 457, 23],⟨areaIndex (2,3,5),true,(776747/1000000)⟩⟩, .regular ⟨.polynomial 63,[26, 458, 38],⟨areaIndex (2,4,5),true,(48533/100000)⟩⟩,
   .regular ⟨.polynomial 65,[459, 33, 444],⟨areaIndex (2,5,7),true,(8653/20000)⟩⟩, .regular ⟨.polynomial 66,[460, 33, 443],⟨areaIndex (2,5,9),true,(1017/2000)⟩⟩,
   .regular ⟨.polynomial 119,[41, 94, 105],⟨areaIndex (4,5,6),true,(361377/1000000)⟩⟩, .regular ⟨.polynomial 120,[38, 450, 446],⟨areaIndex (4,5,9),true,(378941/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(378941/1000000)⟩, ⟨areaIndex (4,5,6),true,(361377/1000000)⟩, ⟨areaIndex (2,5,9),true,(1017/2000)⟩,
   ⟨areaIndex (2,5,7),true,(8653/20000)⟩, ⟨areaIndex (2,4,5),true,(48533/100000)⟩, ⟨areaIndex (2,3,5),true,(776747/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(407219/1000000)⟩, ⟨areaIndex (1,5,7),true,(52737/100000)⟩, ⟨areaIndex (1,7,9),false,(85331/200000)⟩,
   ⟨areaIndex (1,3,8),true,(431997/1000000)⟩, ⟨areaIndex (1,3,4),true,(527837/1000000)⟩, ⟨areaIndex (1,3,4),false,(29931/40000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 100,[45, 451, 445],⟨areaIndex (4,8,9),true,(157519/500000)⟩⟩, .regular ⟨.polynomial 101,[16],⟨areaIndex (1,2,5),true,(64947/125000)⟩⟩,
   .regular ⟨.polynomial 68,[7],⟨areaIndex (3,4,5),false,(223253/1000000)⟩⟩, .regular ⟨.polynomial 69,[9],⟨areaIndex (2,4,5),false,(592781/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[8],⟨areaIndex (2,3,4),false,(51467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[449, 484, 500, 57, 30, 445],⟨areaIndex (0,3,6),false,(558393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[450, 485, 501, 58, 28, 21],⟨areaIndex (2,3,6),true,(85157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, false⟩,[451, 486, 502, 59, 55, 21],⟨areaIndex (2,4,6),true,(170913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[452, 487, 503, 60, 40, 21],⟨areaIndex (2,6,7),true,(4751/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[453, 488, 504, 61, 26, 47, 475],⟨areaIndex (4,6,7),true,(105223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[454, 489, 505, 62, 26, 17, 13],⟨areaIndex (5,6,7),true,(405651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[455, 490, 506, 63, 55, 41, 474],⟨areaIndex (5,6,8),true,(15231/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(15231/125000)⟩, ⟨areaIndex (5,6,7),true,(405651/1000000)⟩, ⟨areaIndex (4,6,7),true,(105223/500000)⟩,
   ⟨areaIndex (2,6,7),true,(4751/20000)⟩, ⟨areaIndex (2,4,6),true,(170913/500000)⟩, ⟨areaIndex (2,3,6),true,(85157/250000)⟩,
   ⟨areaIndex (0,3,6),false,(558393/1000000)⟩, ⟨areaIndex (2,3,4),false,(51467/100000)⟩, ⟨areaIndex (2,4,5),false,(592781/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(223253/1000000)⟩, ⟨areaIndex (1,2,5),true,(64947/125000)⟩, ⟨areaIndex (4,8,9),true,(157519/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[456, 491, 507, 64, 86, 39, 52],⟨areaIndex (6,7,9),true,(191153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[38, 485, 502, 99, 39, 453],⟨areaIndex (0,2,7),false,(553139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[39, 486, 503, 100, 458, 449],⟨areaIndex (1,2,7),false,(6313/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[40, 487, 504, 101, 37, 30],⟨areaIndex (2,3,7),true,(187131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[41, 488, 505, 102, 69, 14, 365],⟨areaIndex (2,5,7),false,(256813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[42, 489, 506, 103, 36, 27],⟨areaIndex (3,4,7),true,(134559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[460, 489, 504, 101, 37, 28],⟨areaIndex (3,4,8),true,(46841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[39, 0, 505, 507, 45, 34, 33],⟨areaIndex (1,2,8),true,(384481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[14, 477, 43, 509, 38, 479],⟨areaIndex (3,5,7),true,(89091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,0,4, true⟩,[456, 14, 494, 500, 92, 69, 40],⟨areaIndex (0,4,6),true,(81001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,0,1, false⟩,[456, 14, 57, 501, 48, 93],⟨areaIndex (0,1,6),true,(783/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,9, false⟩,[457, 15, 58, 502, 464, 44, 508],⟨areaIndex (0,6,9),false,(369719/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(369719/1000000)⟩, ⟨areaIndex (0,1,6),true,(783/6250)⟩, ⟨areaIndex (0,4,6),true,(81001/200000)⟩,
   ⟨areaIndex (3,5,7),true,(89091/500000)⟩, ⟨areaIndex (1,2,8),true,(384481/1000000)⟩, ⟨areaIndex (3,4,8),true,(46841/250000)⟩,
   ⟨areaIndex (3,4,7),true,(134559/1000000)⟩, ⟨areaIndex (2,5,7),false,(256813/500000)⟩, ⟨areaIndex (2,3,7),true,(187131/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(6313/12500)⟩, ⟨areaIndex (0,2,7),false,(553139/1000000)⟩, ⟨areaIndex (6,7,9),true,(191153/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,3,4, true⟩,[458, 16, 59, 503, 35, 19],⟨areaIndex (3,4,6),false,(147973/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,4,5, true⟩,[459, 17, 60, 504, 455, 21],⟨areaIndex (4,5,6),false,(468193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,2,4, true⟩,[11, 17, 496, 505, 460, 492],⟨areaIndex (2,4,6),false,(434237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,4,8, false⟩,[12, 18, 497, 506, 498, 58, 72],⟨areaIndex (4,6,8),true,(133481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[458, 71, 58, 499, 498, 18, 17],⟨areaIndex (6,7,8),true,(2459/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[458, 480, 56, 67, 471, 470],⟨areaIndex (0,1,7),false,(431763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 12, 496, 14, 56, 102, 101],⟨areaIndex (0,1,7),true,(185763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[380, 10, 34, 15, 498, 33],⟨areaIndex (2,7,9),true,(5971/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[381, 11, 35, 16, 28, 29],⟨areaIndex (4,5,7),false,(29421/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,1, false⟩,[16, 481, 70, 496, 59, 531, 2],⟨areaIndex (0,1,8),true,(182417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[17, 482, 71, 497, 87, 50],⟨areaIndex (0,5,8),true,(105479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[18, 483, 72, 498, 31, 501],⟨areaIndex (2,4,8),false,(180639/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(180639/500000)⟩, ⟨areaIndex (0,5,8),true,(105479/1000000)⟩, ⟨areaIndex (0,1,8),true,(182417/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(29421/100000)⟩, ⟨areaIndex (2,7,9),true,(5971/40000)⟩, ⟨areaIndex (0,1,7),true,(185763/500000)⟩,
   ⟨areaIndex (0,1,7),false,(431763/1000000)⟩, ⟨areaIndex (6,7,8),true,(2459/12500)⟩, ⟨areaIndex (4,6,8),true,(133481/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(434237/1000000)⟩, ⟨areaIndex (4,5,6),false,(468193/1000000)⟩, ⟨areaIndex (3,4,6),false,(147973/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[19, 484, 73, 499, 40, 75],⟨areaIndex (4,5,8),true,(122811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,4,5, false⟩,[458, 24, 488, 27, 38, 37],⟨areaIndex (4,5,7),true,(193433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[459, 25, 489, 28, 10, 37],⟨areaIndex (4,7,8),true,(134317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[460, 26, 490, 29, 460],⟨areaIndex (6,7,9),false,(35321/125000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 535, 519],⟨areaIndex (0,1,2),true,(3891/12500)⟩⟩, .regular ⟨.polynomial 1,[10, 530, 513],⟨areaIndex (0,1,3),true,(278763/500000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 528, 513],⟨areaIndex (0,1,4),true,(368417/1000000)⟩⟩, .regular ⟨.polynomial 72,[531, 529, 24],⟨areaIndex (0,3,4),true,(93341/250000)⟩⟩,
   .regular ⟨.polynomial 77,[530, 525, 5],⟨areaIndex (0,4,7),true,(320317/1000000)⟩⟩, .regular ⟨.polynomial 122,[10, 526, 493],⟨areaIndex (0,5,7),true,(291479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[525, 519, 39],⟨areaIndex (1,2,3),true,(131657/250000)⟩⟩, .regular ⟨.polynomial 78,[526, 82, 39],⟨areaIndex (1,2,4),true,(307623/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(307623/500000)⟩, ⟨areaIndex (1,2,3),true,(131657/250000)⟩, ⟨areaIndex (0,5,7),true,(291479/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(320317/1000000)⟩, ⟨areaIndex (0,3,4),true,(93341/250000)⟩, ⟨areaIndex (0,1,4),true,(368417/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(278763/500000)⟩, ⟨areaIndex (0,1,2),true,(3891/12500)⟩, ⟨areaIndex (6,7,9),false,(35321/125000)⟩,
   ⟨areaIndex (4,7,8),true,(134317/1000000)⟩, ⟨areaIndex (4,5,7),true,(193433/1000000)⟩, ⟨areaIndex (4,5,8),true,(122811/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 79,[527, 518, 39],⟨areaIndex (1,2,7),true,(8471/20000)⟩⟩, .regular ⟨.polynomial 138,[521, 87, 31],⟨areaIndex (1,3,4),true,(66169/125000)⟩⟩,
   .regular ⟨.polynomial 123,[34, 87, 506],⟨areaIndex (2,3,8),true,(526781/1000000)⟩⟩, .regular ⟨.polynomial 4,[82, 514, 14],⟨areaIndex (2,4,5),true,(123153/250000)⟩⟩,
   .regular ⟨.polynomial 80,[518, 20, 503],⟨areaIndex (2,4,9),true,(13411/40000)⟩⟩, .regular ⟨.polynomial 125,[16, 25, 41],⟨areaIndex (4,5,6),true,(18907/50000)⟩⟩,
   .regular ⟨.polynomial 126,[16, 505, 501],⟨areaIndex (4,5,9),true,(379433/1000000)⟩⟩, .regular ⟨.polynomial 104,[16, 506, 500],⟨areaIndex (4,8,9),true,(320317/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[44, 504, 27],⟨areaIndex (5,6,7),true,(25723/62500)⟩⟩, .regular ⟨.polynomial 6,[16, 11, 555, 89, 27],⟨areaIndex (0,2,5),true,(61663/200000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 93, 15, 537, 492],⟨areaIndex (0,1,6),true,(63277/500000)⟩⟩, .regular ⟨.polynomial 139,[18, 61, 1, 71, 301],⟨areaIndex (0,2,9),true,(2957/10000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(2957/10000)⟩, ⟨areaIndex (0,1,6),true,(63277/500000)⟩, ⟨areaIndex (0,2,5),true,(61663/200000)⟩,
   ⟨areaIndex (5,6,7),true,(25723/62500)⟩, ⟨areaIndex (4,8,9),true,(320317/1000000)⟩, ⟨areaIndex (4,5,9),true,(379433/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(18907/50000)⟩, ⟨areaIndex (2,4,9),true,(13411/40000)⟩, ⟨areaIndex (2,4,5),true,(123153/250000)⟩,
   ⟨areaIndex (2,3,8),true,(526781/1000000)⟩, ⟨areaIndex (1,3,4),true,(66169/125000)⟩, ⟨areaIndex (1,2,7),true,(8471/20000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 14,[555, 11, 92, 539, 504],⟨areaIndex (2,6,7),true,(23971/100000)⟩⟩, .regular ⟨.polynomial 140,[556, 73, 1, 540, 505],⟨areaIndex (2,6,9),true,(114003/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 9, 547, 14, 491],⟨areaIndex (0,2,4),true,(8377/12500)⟩⟩, .regular ⟨.polynomial 21,[19, 534, 549, 13, 505],⟨areaIndex (3,4,8),true,(37649/200000)⟩⟩,
   .regular ⟨.polynomial 129,[10, 515, 9, 54, 485],⟨areaIndex (4,5,7),true,(19627/100000)⟩⟩, .regular ⟨.polynomial 107,[55, 9, 37, 516, 486],⟨areaIndex (4,7,8),true,(136213/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[8, 514, 20, 529, 49],⟨areaIndex (0,5,8),true,(54301/500000)⟩⟩, .regular ⟨.polynomial 130,[15, 515, 530, 2, 50],⟨areaIndex (4,5,8),true,(31183/250000)⟩⟩,
   .regular ⟨.polynomial 24,[563, 541, 92, 547, 487],⟨areaIndex (2,3,6),true,(345363/1000000)⟩⟩, .regular ⟨.polynomial 86,[564, 104, 47, 548, 488],⟨areaIndex (2,4,6),true,(87727/250000)⟩⟩,
   .regular ⟨.polynomial 141,[102, 542, 559, 21, 40],⟨areaIndex (2,3,7),true,(47351/250000)⟩⟩, .regular ⟨.polynomial 142,[40, 537, 26, 22, 57],⟨areaIndex (1,4,7),true,(153869/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(153869/500000)⟩, ⟨areaIndex (2,3,7),true,(47351/250000)⟩, ⟨areaIndex (2,4,6),true,(87727/250000)⟩,
   ⟨areaIndex (2,3,6),true,(345363/1000000)⟩, ⟨areaIndex (4,5,8),true,(31183/250000)⟩, ⟨areaIndex (0,5,8),true,(54301/500000)⟩,
   ⟨areaIndex (4,7,8),true,(136213/1000000)⟩, ⟨areaIndex (4,5,7),true,(19627/100000)⟩, ⟨areaIndex (3,4,8),true,(37649/200000)⟩,
   ⟨areaIndex (0,2,4),true,(8377/12500)⟩, ⟨areaIndex (2,6,9),true,(114003/1000000)⟩, ⟨areaIndex (2,6,7),true,(23971/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 143,[561, 0, 27, 544, 42],⟨areaIndex (3,4,7),true,(1691/12500)⟩⟩, .regular ⟨.polynomial 144,[28, 520, 27, 524, 40],⟨areaIndex (0,7,9),true,(193389/1000000)⟩⟩,
   .regular ⟨.polynomial 131,[540, 521, 77, 525, 41],⟨areaIndex (2,7,9),true,(83079/500000)⟩⟩, .regular ⟨.polynomial 88,[65, 522, 526, 18, 35],⟨areaIndex (4,5,7),true,(204719/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 565, 542, 34, 27, 32, 516],⟨areaIndex (1,4,7),true,(31231/100000)⟩⟩, .regular ⟨.polynomial 33,[80, 548, 525, 29, 540, 0, 507],⟨areaIndex (2,7,8),true,(256259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[541, 111, 524, 30, 80, 549, 508],⟨areaIndex (2,8,9),true,(84727/250000)⟩⟩, .regular ⟨.polynomial 35,[16, 549, 545, 20, 34, 558, 65],⟨areaIndex (1,4,6),true,(187807/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 543, 551, 22, 566, 78, 76],⟨areaIndex (0,1,8),true,(37537/200000)⟩⟩, .regular ⟨.polynomial 145,[552, 83, 25, 79, 114, 544, 77],⟨areaIndex (1,8,9),true,(466459/1000000)⟩⟩,
   .regular ⟨.polynomial 146,[91, 577, 570, 561, 1, 13, 107],⟨areaIndex (2,6,8),true,(36601/200000)⟩⟩, .regular ⟨.polynomial 41,[524, 56, 116, 578, 568, 562, 40],⟨areaIndex (2,6,9),false,(257629/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,6,9),false,(257629/1000000)⟩, ⟨areaIndex (2,6,8),true,(36601/200000)⟩, ⟨areaIndex (1,8,9),true,(466459/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(37537/200000)⟩, ⟨areaIndex (1,4,6),true,(187807/1000000)⟩, ⟨areaIndex (2,8,9),true,(84727/250000)⟩,
   ⟨areaIndex (2,7,8),true,(256259/1000000)⟩, ⟨areaIndex (1,4,7),true,(31231/100000)⟩, ⟨areaIndex (4,5,7),true,(204719/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(83079/500000)⟩, ⟨areaIndex (0,7,9),true,(193389/1000000)⟩, ⟨areaIndex (3,4,7),true,(1691/12500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 41,[41, 22, 117, 579, 569, 563, 57],⟨areaIndex (0,1,9),true,(389951/1000000)⟩⟩, .regular ⟨.polynomial 42,[42, 10, 570, 36, 0, 551, 71],⟨areaIndex (1,4,9),true,(353821/500000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 11, 571, 37, 1, 552, 515],⟨areaIndex (0,2,7),true,(95301/200000)⟩⟩, .regular ⟨.polynomial 45,[46, 21, 38, 573, 0, 558, 57],⟨areaIndex (2,4,8),true,(292071/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[47, 536, 39, 21, 57, 551, 74],⟨areaIndex (1,5,8),true,(197959/1000000)⟩⟩, .regular ⟨.polynomial 93,[47, 537, 561, 22, 578, 0, 59],⟨areaIndex (3,5,8),true,(4653/25000)⟩⟩,
   .regular ⟨.polynomial 94,[49, 546, 43, 571, 48, 12, 530],⟨areaIndex (1,7,8),true,(129033/500000)⟩⟩, .regular ⟨.polynomial 132,[43, 536, 562, 16, 71, 542, 55],⟨areaIndex (1,7,9),true,(300121/1000000)⟩⟩,
   .regular ⟨.polynomial 147,[536, 50, 532],⟨areaIndex (1,2,3),false,(319603/500000)⟩⟩, .regular ⟨.polynomial 95,[34, 588, 572],⟨areaIndex (0,1,2),true,(156277/500000)⟩⟩,
   .regular ⟨.polynomial 96,[513, 88, 567],⟨areaIndex (0,1,3),false,(310273/500000)⟩⟩, .regular ⟨.polynomial 96,[53, 514, 568],⟨areaIndex (0,3,6),true,(495373/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(495373/1000000)⟩, ⟨areaIndex (0,1,3),false,(310273/500000)⟩, ⟨areaIndex (0,1,2),true,(156277/500000)⟩,
   ⟨areaIndex (1,2,3),false,(319603/500000)⟩, ⟨areaIndex (1,7,9),true,(300121/1000000)⟩, ⟨areaIndex (1,7,8),true,(129033/500000)⟩,
   ⟨areaIndex (3,5,8),true,(4653/25000)⟩, ⟨areaIndex (1,5,8),true,(197959/1000000)⟩, ⟨areaIndex (2,4,8),true,(292071/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(95301/200000)⟩, ⟨areaIndex (1,4,9),true,(353821/500000)⟩, ⟨areaIndex (0,1,9),true,(389951/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 51,[15, 582, 567],⟨areaIndex (0,1,4),true,(74737/200000)⟩⟩, .regular ⟨.polynomial 53,[10, 586, 26],⟨areaIndex (0,2,3),true,(758909/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[593, 74, 14],⟨areaIndex (0,2,9),false,(133587/250000)⟩⟩, .regular ⟨.polynomial 112,[3, 445, 74],⟨areaIndex (0,3,4),false,(595559/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[588, 586, 36],⟨areaIndex (0,3,4),true,(74849/200000)⟩⟩, .regular ⟨.polynomial 56,[589, 34, 11],⟨areaIndex (0,3,5),true,(193861/500000)⟩⟩,
   .regular ⟨.polynomial 98,[588, 583, 36],⟨areaIndex (0,4,7),true,(322213/1000000)⟩⟩, .regular ⟨.polynomial 113,[36, 584, 551],⟨areaIndex (0,5,7),true,(147301/500000)⟩⟩,
   .regular ⟨.polynomial 58,[583, 577, 35],⟨areaIndex (1,2,3),true,(531363/1000000)⟩⟩, .regular ⟨.polynomial 59,[584, 25, 35],⟨areaIndex (1,2,4),true,(126343/200000)⟩⟩,
   .regular ⟨.polynomial 61,[585, 576, 45],⟨areaIndex (1,2,7),true,(42571/100000)⟩⟩, .regular ⟨.polynomial 134,[0, 115, 32],⟨areaIndex (1,2,9),true,(165213/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(165213/1000000)⟩, ⟨areaIndex (1,2,7),true,(42571/100000)⟩, ⟨areaIndex (1,2,4),true,(126343/200000)⟩,
   ⟨areaIndex (1,2,3),true,(531363/1000000)⟩, ⟨areaIndex (0,5,7),true,(147301/500000)⟩, ⟨areaIndex (0,4,7),true,(322213/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(193861/500000)⟩, ⟨areaIndex (0,3,4),true,(74849/200000)⟩, ⟨areaIndex (0,3,4),false,(595559/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(133587/250000)⟩, ⟨areaIndex (0,2,3),true,(758909/1000000)⟩, ⟨areaIndex (0,1,4),true,(74737/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 135,[580, 31, 35],⟨areaIndex (1,3,4),true,(54059/100000)⟩⟩, .regular ⟨.polynomial 148,[118, 20, 19],⟨areaIndex (1,3,5),true,(204019/250000)⟩⟩,
   .regular ⟨.polynomial 136,[582, 19, 566],⟨areaIndex (1,3,8),true,(222033/500000)⟩⟩, .regular ⟨.polynomial 115,[582, 22, 43],⟨areaIndex (1,4,5),true,(415691/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[23, 21, 560],⟨areaIndex (1,5,7),true,(21961/40000)⟩⟩, .regular ⟨.polynomial 117,[42, 579, 40],⟨areaIndex (2,3,4),true,(104421/250000)⟩⟩,
   .regular ⟨.polynomial 137,[63, 577, 24],⟨areaIndex (2,3,5),true,(805901/1000000)⟩⟩, .regular ⟨.polynomial 63,[27, 578, 47],⟨areaIndex (2,4,5),true,(509803/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[582, 41, 567],⟨areaIndex (2,4,9),true,(176079/500000)⟩⟩, .regular ⟨.polynomial 65,[580, 39, 565],⟨areaIndex (2,5,7),true,(442259/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[581, 39, 564],⟨areaIndex (2,5,9),true,(131227/250000)⟩⟩, .regular ⟨.polynomial 149,[93, 64, 540],⟨areaIndex (5,6,9),false,(337387/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(337387/500000)⟩, ⟨areaIndex (2,5,9),true,(131227/250000)⟩, ⟨areaIndex (2,5,7),true,(442259/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(176079/500000)⟩, ⟨areaIndex (2,4,5),true,(509803/1000000)⟩, ⟨areaIndex (2,3,5),true,(805901/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(104421/250000)⟩, ⟨areaIndex (1,5,7),true,(21961/40000)⟩, ⟨areaIndex (1,4,5),true,(415691/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(222033/500000)⟩, ⟨areaIndex (1,3,5),true,(204019/250000)⟩, ⟨areaIndex (1,3,4),true,(54059/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 120,[44, 571, 567],⟨areaIndex (4,5,9),true,(390719/1000000)⟩⟩, .regular ⟨.polynomial 100,[55, 572, 566],⟨areaIndex (4,8,9),true,(322213/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[17],⟨areaIndex (1,2,5),true,(531363/1000000)⟩⟩, .regular ⟨.polynomial 68,[8],⟨areaIndex (3,4,5),false,(194099/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10],⟨areaIndex (2,4,5),false,(145579/250000)⟩⟩, .regular ⟨.polynomial 69,[9],⟨areaIndex (2,3,4),false,(490197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[570, 605, 621, 67, 31, 566],⟨areaIndex (0,3,6),false,(558273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, false⟩,[571, 606, 622, 68, 29, 22],⟨areaIndex (2,3,6),true,(70347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, false⟩,[572, 607, 623, 69, 65, 22],⟨areaIndex (2,4,6),true,(177449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[573, 608, 624, 70, 42, 22],⟨areaIndex (2,6,7),true,(61487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[574, 609, 625, 71, 27, 53, 596],⟨areaIndex (4,6,7),true,(215269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[575, 610, 626, 72, 27, 18, 13],⟨areaIndex (5,6,7),true,(418733/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(418733/1000000)⟩, ⟨areaIndex (4,6,7),true,(215269/1000000)⟩, ⟨areaIndex (2,6,7),true,(61487/250000)⟩,
   ⟨areaIndex (2,4,6),true,(177449/500000)⟩, ⟨areaIndex (2,3,6),true,(70347/200000)⟩, ⟨areaIndex (0,3,6),false,(558273/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(490197/1000000)⟩, ⟨areaIndex (2,4,5),false,(145579/250000)⟩, ⟨areaIndex (3,4,5),false,(194099/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(531363/1000000)⟩, ⟨areaIndex (4,8,9),true,(322213/1000000)⟩, ⟨areaIndex (4,5,9),true,(390719/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[576, 611, 627, 73, 65, 43, 595],⟨areaIndex (5,6,8),true,(25173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[577, 612, 628, 74, 59, 41, 58],⟨areaIndex (6,7,9),true,(2101/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[39, 606, 623, 103, 40, 574],⟨areaIndex (0,2,7),false,(552289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[40, 607, 624, 104, 579, 42],⟨areaIndex (1,2,7),false,(498741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[41, 608, 625, 105, 38, 31],⟨areaIndex (2,3,7),true,(19337/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[42, 609, 626, 106, 79, 14, 486],⟨areaIndex (2,5,7),false,(509299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[43, 610, 627, 107, 37, 29],⟨areaIndex (3,4,7),true,(8569/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[44, 611, 628, 108, 37, 29],⟨areaIndex (3,5,7),true,(18041/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[582, 611, 626, 59, 39, 31],⟨areaIndex (3,4,8),true,(47693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[41, 0, 627, 629, 47, 36, 35],⟨areaIndex (1,2,8),true,(396561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,0,4, true⟩,[49, 14, 615, 621, 45, 79, 41],⟨areaIndex (0,4,6),true,(416901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,1,8, true⟩,[50, 15, 616, 622, 1, 32],⟨areaIndex (1,6,8),true,(24461/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(24461/200000)⟩, ⟨areaIndex (0,4,6),true,(416901/1000000)⟩, ⟨areaIndex (1,2,8),true,(396561/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(47693/250000)⟩, ⟨areaIndex (3,5,7),true,(18041/100000)⟩, ⟨areaIndex (3,4,7),true,(8569/62500)⟩,
   ⟨areaIndex (2,5,7),false,(509299/1000000)⟩, ⟨areaIndex (2,3,7),true,(19337/100000)⟩, ⟨areaIndex (1,2,7),false,(498741/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(552289/1000000)⟩, ⟨areaIndex (6,7,9),true,(2101/10000)⟩, ⟨areaIndex (5,6,8),true,(25173/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,0,1, false⟩,[578, 15, 64, 623, 50, 47],⟨areaIndex (0,1,6),true,(130793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,9, false⟩,[579, 16, 65, 624, 586, 46, 630],⟨areaIndex (0,6,9),false,(36327/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,2,4, true⟩,[10, 16, 616, 625, 580, 612],⟨areaIndex (2,4,6),false,(430697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,4,8, false⟩,[11, 17, 617, 626, 618, 59, 81],⟨areaIndex (4,6,8),true,(69089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[578, 80, 59, 619, 618, 17, 16],⟨areaIndex (6,7,8),true,(1017/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[578, 600, 57, 72, 591, 590],⟨areaIndex (0,1,7),false,(429811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,5, false⟩,[578, 596, 68, 61, 38, 29],⟨areaIndex (4,5,8),true,(12507/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 12, 617, 14, 57, 109, 54],⟨areaIndex (0,1,7),true,(47893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[501, 12, 34, 15, 27, 28],⟨areaIndex (4,5,7),false,(268871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[28, 2, 616, 65, 27, 29],⟨areaIndex (3,4,8),false,(65849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[16, 602, 76, 617, 96, 50],⟨areaIndex (0,5,8),true,(22019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[17, 603, 77, 618, 30, 621],⟨areaIndex (2,4,8),false,(88167/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(88167/250000)⟩, ⟨areaIndex (0,5,8),true,(22019/200000)⟩, ⟨areaIndex (3,4,8),false,(65849/250000)⟩,
   ⟨areaIndex (4,5,7),false,(268871/1000000)⟩, ⟨areaIndex (0,1,7),true,(47893/125000)⟩, ⟨areaIndex (4,5,8),true,(12507/100000)⟩,
   ⟨areaIndex (0,1,7),false,(429811/1000000)⟩, ⟨areaIndex (6,7,8),true,(1017/5000)⟩, ⟨areaIndex (4,6,8),true,(69089/500000)⟩,
   ⟨areaIndex (2,4,6),false,(430697/1000000)⟩, ⟨areaIndex (0,6,9),false,(36327/100000)⟩, ⟨areaIndex (0,1,6),true,(130793/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[18, 604, 78, 619, 40, 80],⟨areaIndex (4,5,8),true,(65237/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[578, 23, 608, 26, 9, 35],⟨areaIndex (4,7,8),true,(140291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[579, 24, 609, 27, 579],⟨areaIndex (6,7,9),false,(55549/200000)⟩⟩, .regular ⟨.polynomial 0,[14, 654, 638],⟨areaIndex (0,1,2),true,(316793/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 649, 632],⟨areaIndex (0,1,3),true,(71143/125000)⟩⟩, .regular ⟨.polynomial 102,[74, 650, 24],⟨areaIndex (0,2,3),true,(6103/8000)⟩⟩,
   .regular ⟨.polynomial 72,[650, 648, 21],⟨areaIndex (0,3,4),true,(94193/250000)⟩⟩, .regular ⟨.polynomial 77,[649, 644, 5],⟨areaIndex (0,4,7),true,(326291/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[9, 645, 612],⟨areaIndex (0,5,7),true,(59219/200000)⟩⟩, .regular ⟨.polynomial 2,[644, 638, 37],⟨areaIndex (1,2,3),true,(107547/200000)⟩⟩,
   .regular ⟨.polynomial 78,[645, 86, 37],⟨areaIndex (1,2,4),true,(127141/200000)⟩⟩, .regular ⟨.polynomial 79,[646, 637, 37],⟨areaIndex (1,2,7),true,(107987/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(107987/250000)⟩, ⟨areaIndex (1,2,4),true,(127141/200000)⟩, ⟨areaIndex (1,2,3),true,(107547/200000)⟩,
   ⟨areaIndex (0,5,7),true,(59219/200000)⟩, ⟨areaIndex (0,4,7),true,(326291/1000000)⟩, ⟨areaIndex (0,3,4),true,(94193/250000)⟩,
   ⟨areaIndex (0,2,3),true,(6103/8000)⟩, ⟨areaIndex (0,1,3),true,(71143/125000)⟩, ⟨areaIndex (0,1,2),true,(316793/1000000)⟩,
   ⟨areaIndex (6,7,9),false,(55549/200000)⟩, ⟨areaIndex (4,7,8),true,(140291/1000000)⟩, ⟨areaIndex (4,5,8),true,(65237/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 150,[647, 24, 85],⟨areaIndex (1,2,8),true,(39831/100000)⟩⟩, .regular ⟨.polynomial 123,[32, 91, 625],⟨areaIndex (2,3,8),true,(542629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 633, 13],⟨areaIndex (2,4,5),true,(103109/200000)⟩⟩, .regular ⟨.polynomial 151,[628, 627, 22],⟨areaIndex (3,6,8),true,(1947/5000)⟩⟩,
   .regular ⟨.polynomial 125,[15, 24, 39],⟨areaIndex (4,5,6),true,(394517/1000000)⟩⟩, .regular ⟨.polynomial 104,[15, 624, 618],⟨areaIndex (4,8,9),true,(326291/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[41, 622, 25],⟨areaIndex (5,6,7),true,(84453/200000)⟩⟩, .regular ⟨.polynomial 6,[15, 10, 673, 88, 25],⟨areaIndex (0,2,5),true,(16067/50000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 96, 79, 655, 610],⟨areaIndex (0,1,6),true,(131907/1000000)⟩⟩, .regular ⟨.polynomial 152,[15, 656, 672, 11, 621],⟨areaIndex (2,3,6),true,(354553/1000000)⟩⟩,
   .regular ⟨.polynomial 139,[18, 59, 2, 70, 420],⟨areaIndex (0,2,9),true,(82719/250000)⟩⟩, .regular ⟨.polynomial 14,[674, 11, 92, 658, 623],⟨areaIndex (2,6,7),true,(247649/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(247649/1000000)⟩, ⟨areaIndex (0,2,9),true,(82719/250000)⟩, ⟨areaIndex (2,3,6),true,(354553/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(131907/1000000)⟩, ⟨areaIndex (0,2,5),true,(16067/50000)⟩, ⟨areaIndex (5,6,7),true,(84453/200000)⟩,
   ⟨areaIndex (4,8,9),true,(326291/1000000)⟩, ⟨areaIndex (4,5,6),true,(394517/1000000)⟩, ⟨areaIndex (3,6,8),true,(1947/5000)⟩,
   ⟨areaIndex (2,4,5),true,(103109/200000)⟩, ⟨areaIndex (2,3,8),true,(542629/1000000)⟩, ⟨areaIndex (1,2,8),true,(39831/100000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 140,[675, 72, 1, 659, 624],⟨areaIndex (2,6,9),true,(33809/250000)⟩⟩, .regular ⟨.polynomial 20,[84, 64, 666, 14, 610],⟨areaIndex (0,2,4),true,(27891/40000)⟩⟩,
   .regular ⟨.polynomial 129,[9, 633, 61, 51, 603],⟨areaIndex (4,5,7),true,(103069/500000)⟩⟩, .regular ⟨.polynomial 107,[52, 9, 35, 634, 604],⟨areaIndex (4,7,8),true,(141789/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[8, 632, 19, 647, 46],⟨areaIndex (0,5,8),true,(56373/500000)⟩⟩, .regular ⟨.polynomial 130,[14, 633, 648, 2, 47],⟨areaIndex (4,5,8),true,(65891/500000)⟩⟩,
   .regular ⟨.polynomial 86,[681, 106, 43, 665, 605],⟨areaIndex (2,4,6),true,(362467/1000000)⟩⟩, .regular ⟨.polynomial 141,[100, 659, 676, 19, 37],⟨areaIndex (2,3,7),true,(39313/200000)⟩⟩,
   .regular ⟨.polynomial 142,[36, 654, 24, 20, 53],⟨areaIndex (1,4,7),true,(319711/1000000)⟩⟩, .regular ⟨.polynomial 143,[678, 0, 25, 661, 39],⟨areaIndex (3,4,7),true,(69889/500000)⟩⟩,
   .regular ⟨.polynomial 144,[26, 637, 25, 641, 37],⟨areaIndex (0,7,9),true,(215277/1000000)⟩⟩, .regular ⟨.polynomial 131,[657, 638, 73, 642, 38],⟨areaIndex (2,7,9),true,(185141/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(185141/1000000)⟩, ⟨areaIndex (0,7,9),true,(215277/1000000)⟩, ⟨areaIndex (3,4,7),true,(69889/500000)⟩,
   ⟨areaIndex (1,4,7),true,(319711/1000000)⟩, ⟨areaIndex (2,3,7),true,(39313/200000)⟩, ⟨areaIndex (2,4,6),true,(362467/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(65891/500000)⟩, ⟨areaIndex (0,5,8),true,(56373/500000)⟩, ⟨areaIndex (4,7,8),true,(141789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(103069/500000)⟩, ⟨areaIndex (0,2,4),true,(27891/40000)⟩, ⟨areaIndex (2,6,9),true,(33809/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 88,[61, 639, 643, 17, 33],⟨areaIndex (4,5,7),true,(213471/1000000)⟩⟩, .regular ⟨.polynomial 153,[681, 45, 679, 21, 39],⟨areaIndex (0,6,8),true,(186277/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 683, 660, 33, 26, 31, 634],⟨areaIndex (1,4,7),true,(160591/500000)⟩⟩, .regular ⟨.polynomial 154,[629, 49, 78, 18, 109, 690, 52],⟨areaIndex (1,2,9),false,(353311/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[78, 667, 644, 29, 659, 1, 626],⟨areaIndex (2,7,8),true,(65899/250000)⟩⟩, .regular ⟨.polynomial 35,[15, 667, 663, 20, 33, 676, 62],⟨areaIndex (1,4,6),true,(19457/100000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 661, 669, 22, 684, 75, 73],⟨areaIndex (0,1,8),true,(97931/500000)⟩⟩, .regular ⟨.polynomial 145,[670, 80, 25, 76, 113, 662, 74],⟨areaIndex (1,8,9),true,(494587/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[641, 53, 114, 695, 685, 679, 103],⟨areaIndex (2,6,9),false,(120531/500000)⟩⟩, .regular ⟨.polynomial 41,[104, 20, 115, 696, 686, 680, 54],⟨areaIndex (0,1,9),true,(419989/1000000)⟩⟩,
   .regular ⟨.polynomial 155,[700, 22, 89, 697, 37, 681, 52],⟨areaIndex (2,5,6),true,(118223/500000)⟩⟩, .regular ⟨.polynomial 42,[106, 11, 688, 35, 1, 669, 632],⟨areaIndex (0,2,7),true,(248351/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(248351/500000)⟩, ⟨areaIndex (2,5,6),true,(118223/500000)⟩, ⟨areaIndex (0,1,9),true,(419989/1000000)⟩,
   ⟨areaIndex (2,6,9),false,(120531/500000)⟩, ⟨areaIndex (1,8,9),true,(494587/1000000)⟩, ⟨areaIndex (0,1,8),true,(97931/500000)⟩,
   ⟨areaIndex (1,4,6),true,(19457/100000)⟩, ⟨areaIndex (2,7,8),true,(65899/250000)⟩, ⟨areaIndex (1,2,9),false,(353311/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(160591/500000)⟩, ⟨areaIndex (0,6,8),true,(186277/1000000)⟩, ⟨areaIndex (4,5,7),true,(213471/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 45,[44, 20, 36, 690, 0, 675, 54],⟨areaIndex (2,4,8),true,(305441/1000000)⟩⟩, .regular ⟨.polynomial 92,[45, 653, 37, 20, 53, 668, 70],⟨areaIndex (1,5,8),true,(206041/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[45, 654, 678, 21, 695, 0, 56],⟨areaIndex (3,5,8),true,(1537/8000)⟩⟩, .regular ⟨.polynomial 94,[47, 663, 41, 688, 46, 10, 647],⟨areaIndex (1,7,8),true,(268233/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[41, 653, 679, 16, 39, 659, 52],⟨areaIndex (1,7,9),true,(40187/125000)⟩⟩, .regular ⟨.polynomial 147,[653, 48, 649],⟨areaIndex (1,2,3),false,(156897/250000)⟩⟩,
   .regular ⟨.polynomial 95,[33, 705, 689],⟨areaIndex (0,1,2),true,(317907/1000000)⟩⟩, .regular ⟨.polynomial 95,[655, 34, 706],⟨areaIndex (1,2,6),false,(58123/500000)⟩⟩,
   .regular ⟨.polynomial 96,[631, 85, 685],⟨areaIndex (0,1,3),false,(310213/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 699, 684],⟨areaIndex (0,1,4),true,(190931/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 703, 26],⟨areaIndex (0,2,3),true,(786267/1000000)⟩⟩, .regular ⟨.polynomial 98,[701, 696, 31],⟨areaIndex (0,4,7),true,(327789/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(327789/1000000)⟩, ⟨areaIndex (0,2,3),true,(786267/1000000)⟩, ⟨areaIndex (0,1,4),true,(190931/500000)⟩,
   ⟨areaIndex (0,1,3),false,(310213/500000)⟩, ⟨areaIndex (1,2,6),false,(58123/500000)⟩, ⟨areaIndex (0,1,2),true,(317907/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(156897/250000)⟩, ⟨areaIndex (1,7,9),true,(40187/125000)⟩, ⟨areaIndex (1,7,8),true,(268233/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1537/8000)⟩, ⟨areaIndex (1,5,8),true,(206041/1000000)⟩, ⟨areaIndex (2,4,8),true,(305441/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 113,[31, 697, 664],⟨areaIndex (0,5,7),true,(149373/500000)⟩⟩, .regular ⟨.polynomial 156,[51, 651, 91],⟨areaIndex (1,3,4),false,(666967/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[697, 691, 40],⟨areaIndex (1,2,3),true,(540553/1000000)⟩⟩, .regular ⟨.polynomial 59,[698, 21, 32],⟨areaIndex (1,2,4),true,(650037/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[699, 690, 40],⟨areaIndex (1,2,7),true,(433649/1000000)⟩⟩, .regular ⟨.polynomial 148,[110, 15, 14],⟨areaIndex (1,3,5),true,(105279/125000)⟩⟩,
   .regular ⟨.polynomial 115,[693, 16, 36],⟨areaIndex (1,4,5),true,(430823/1000000)⟩⟩, .regular ⟨.polynomial 157,[653, 652, 102],⟨areaIndex (1,5,9),false,(184873/200000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 16, 672],⟨areaIndex (1,5,7),true,(283637/500000)⟩⟩, .regular ⟨.polynomial 117,[37, 691, 35],⟨areaIndex (2,3,4),true,(429343/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[56, 689, 19],⟨areaIndex (2,3,5),true,(413877/500000)⟩⟩, .regular ⟨.polynomial 63,[22, 690, 41],⟨areaIndex (2,4,5),true,(530223/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(530223/1000000)⟩, ⟨areaIndex (2,3,5),true,(413877/500000)⟩, ⟨areaIndex (2,3,4),true,(429343/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(283637/500000)⟩, ⟨areaIndex (1,5,9),false,(184873/200000)⟩, ⟨areaIndex (1,4,5),true,(430823/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(105279/125000)⟩, ⟨areaIndex (1,2,7),true,(433649/1000000)⟩, ⟨areaIndex (1,2,4),true,(650037/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(540553/1000000)⟩, ⟨areaIndex (1,3,4),false,(666967/1000000)⟩, ⟨areaIndex (0,5,7),true,(149373/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 64,[694, 36, 679],⟨areaIndex (2,4,9),true,(371141/1000000)⟩⟩, .regular ⟨.polynomial 158,[26, 28, 109],⟨areaIndex (2,5,9),false,(67939/100000)⟩⟩,
   .regular ⟨.polynomial 65,[693, 33, 678],⟨areaIndex (2,5,7),true,(112399/250000)⟩⟩, .regular ⟨.polynomial 159,[51, 39, 72],⟨areaIndex (2,6,9),true,(31009/200000)⟩⟩,
   .regular ⟨.polynomial 120,[39, 683, 679],⟨areaIndex (4,5,9),true,(399471/1000000)⟩⟩, .regular ⟨.polynomial 100,[49, 684, 678],⟨areaIndex (4,8,9),true,(327789/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[15],⟨areaIndex (1,2,5),true,(540553/1000000)⟩⟩, .regular ⟨.polynomial 68,[8],⟨areaIndex (3,4,5),false,(86123/500000)⟩⟩,
   .regular ⟨.polynomial 69,[10],⟨areaIndex (2,4,5),false,(570657/1000000)⟩⟩, .regular ⟨.polynomial 69,[9],⟨areaIndex (2,3,4),false,(469777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, false⟩,[682, 717, 733, 61, 25, 678],⟨areaIndex (0,3,6),false,(3489/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,4, false⟩,[683, 718, 734, 62, 57, 19],⟨areaIndex (2,4,6),true,(91821/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(91821/250000)⟩, ⟨areaIndex (0,3,6),false,(3489/6250)⟩, ⟨areaIndex (2,3,4),false,(469777/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(570657/1000000)⟩, ⟨areaIndex (3,4,5),false,(86123/500000)⟩, ⟨areaIndex (1,2,5),true,(540553/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(327789/1000000)⟩, ⟨areaIndex (4,5,9),true,(399471/1000000)⟩, ⟨areaIndex (2,6,9),true,(31009/200000)⟩,
   ⟨areaIndex (2,5,7),true,(112399/250000)⟩, ⟨areaIndex (2,5,9),false,(67939/100000)⟩, ⟨areaIndex (2,4,9),true,(371141/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,2,7, false⟩,[684, 719, 735, 63, 36, 19],⟨areaIndex (2,6,7),true,(126809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[685, 720, 736, 64, 25, 46, 707],⟨areaIndex (4,6,7),true,(27401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[686, 721, 737, 65, 25, 17, 11],⟨areaIndex (5,6,7),true,(215137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[687, 722, 738, 66, 58, 37, 706],⟨areaIndex (5,6,8),true,(64599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[688, 723, 739, 67, 53, 35, 52],⟨areaIndex (6,7,9),true,(230527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[32, 717, 734, 93, 34, 685],⟨areaIndex (0,2,7),false,(137857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,2, true⟩,[33, 718, 735, 94, 690, 36],⟨areaIndex (1,2,7),false,(490579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[34, 719, 736, 95, 32, 28],⟨areaIndex (2,3,7),true,(99443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[594, 100, 54, 734, 35, 30, 721],⟨areaIndex (1,3,8),false,(102491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,0,1, false⟩,[683, 9, 51, 728, 38, 35],⟨areaIndex (0,1,6),true,(136273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,7), 6,2,4, true⟩,[3, 9, 720, 729, 684, 716],⟨areaIndex (2,4,6),false,(17039/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,4,8, false⟩,[4, 10, 721, 730, 722, 46, 67],⟨areaIndex (4,6,8),true,(142521/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(142521/1000000)⟩, ⟨areaIndex (2,4,6),false,(17039/40000)⟩, ⟨areaIndex (0,1,6),true,(136273/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(102491/200000)⟩, ⟨areaIndex (2,3,7),true,(99443/500000)⟩, ⟨areaIndex (1,2,7),false,(490579/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(137857/250000)⟩, ⟨areaIndex (6,7,9),true,(230527/1000000)⟩, ⟨areaIndex (5,6,8),true,(64599/500000)⟩,
   ⟨areaIndex (5,6,7),true,(215137/500000)⟩, ⟨areaIndex (4,6,7),true,(27401/125000)⟩, ⟨areaIndex (2,6,7),true,(126809/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[3, 708, 44, 724, 30, 45],⟨areaIndex (3,5,7),true,(93857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,6,7, false⟩,[683, 67, 47, 724, 723, 11, 10],⟨areaIndex (6,7,8),true,(10461/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[683, 705, 45, 59, 696, 695],⟨areaIndex (0,1,7),false,(214049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,5, false⟩,[31, 701, 55, 49, 32, 22],⟨areaIndex (4,5,8),true,(132387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[18, 66, 722, 8, 45, 95, 42],⟨areaIndex (0,1,7),true,(394719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[19, 67, 723, 9, 606, 20],⟨areaIndex (2,5,7),false,(30921/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[607, 5, 27, 10, 21, 22],⟨areaIndex (4,5,7),false,(124017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[22, 3, 722, 54, 21, 23],⟨areaIndex (3,4,8),false,(116983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 708, 63, 723, 25, 35],⟨areaIndex (1,5,8),true,(26031/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 709, 64, 724, 33, 68],⟨areaIndex (4,5,8),true,(69899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, true⟩,[683, 17, 713, 20, 696, 50, 66],⟨areaIndex (1,2,7),false,(121113/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,2,5, false⟩,[684, 18, 714, 21, 26, 60, 33],⟨areaIndex (2,5,7),false,(245637/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(245637/500000)⟩, ⟨areaIndex (1,2,7),false,(121113/250000)⟩, ⟨areaIndex (4,5,8),true,(69899/500000)⟩,
   ⟨areaIndex (1,5,8),true,(26031/125000)⟩, ⟨areaIndex (3,4,8),false,(116983/500000)⟩, ⟨areaIndex (4,5,7),false,(124017/500000)⟩,
   ⟨areaIndex (2,5,7),false,(30921/62500)⟩, ⟨areaIndex (0,1,7),true,(394719/1000000)⟩, ⟨areaIndex (4,5,8),true,(132387/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(214049/500000)⟩, ⟨areaIndex (6,7,8),true,(10461/50000)⟩, ⟨areaIndex (3,5,7),true,(93857/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,4,8, false⟩,[685, 19, 715, 22, 12, 30],⟨areaIndex (4,7,8),true,(9077/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,6,9, true⟩,[686, 20, 716, 23, 686],⟨areaIndex (6,7,9),false,(136903/500000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 761, 745],⟨areaIndex (0,1,2),true,(322273/1000000)⟩⟩, .regular ⟨.polynomial 77,[753, 748, 2],⟨areaIndex (0,4,7),true,(10351/31250)⟩⟩,
   .regular ⟨.polynomial 78,[747, 70, 28],⟨areaIndex (1,2,4),true,(327427/500000)⟩⟩, .regular ⟨.polynomial 79,[748, 739, 28],⟨areaIndex (1,2,7),true,(219809/500000)⟩⟩,
   .regular ⟨.polynomial 3,[741, 9, 8],⟨areaIndex (1,4,5),true,(220523/500000)⟩⟩, .regular ⟨.polynomial 123,[23, 74, 727],⟨areaIndex (2,3,8),true,(277741/500000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 735, 10],⟨areaIndex (2,4,5),true,(538239/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 736, 11],⟨areaIndex (2,4,8),false,(337859/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[12, 22, 30],⟨areaIndex (4,5,6),true,(411517/1000000)⟩⟩, .regular ⟨.polynomial 104,[10, 726, 720],⟨areaIndex (4,8,9),true,(10351/31250)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(10351/31250)⟩, ⟨areaIndex (4,5,6),true,(411517/1000000)⟩, ⟨areaIndex (2,4,8),false,(337859/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(538239/1000000)⟩, ⟨areaIndex (2,3,8),true,(277741/500000)⟩, ⟨areaIndex (1,4,5),true,(220523/500000)⟩,
   ⟨areaIndex (1,2,7),true,(219809/500000)⟩, ⟨areaIndex (1,2,4),true,(327427/500000)⟩, ⟨areaIndex (0,4,7),true,(10351/31250)⟩,
   ⟨areaIndex (0,1,2),true,(322273/1000000)⟩, ⟨areaIndex (6,7,9),false,(136903/500000)⟩, ⟨areaIndex (4,7,8),true,(9077/62500)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 83,[32, 724, 22],⟨areaIndex (5,6,7),true,(215709/500000)⟩⟩, .regular ⟨.polynomial 127,[10, 747, 20, 756, 14],⟨areaIndex (0,1,6),true,(3441/25000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 49, 763, 9, 707],⟨areaIndex (0,2,4),true,(725783/1000000)⟩⟩, .regular ⟨.polynomial 160,[10, 46, 8, 50, 42],⟨areaIndex (1,4,9),true,(149051/200000)⟩⟩,
   .regular ⟨.polynomial 161,[11, 4, 751, 51, 709],⟨areaIndex (2,4,8),true,(12243/40000)⟩⟩, .regular ⟨.polynomial 129,[6, 732, 48, 39, 702],⟨areaIndex (4,5,7),true,(13421/62500)⟩⟩,
   .regular ⟨.polynomial 107,[40, 6, 30, 733, 703],⟨areaIndex (4,7,8),true,(3663/25000)⟩⟩, .regular ⟨.polynomial 130,[10, 731, 746, 1, 19],⟨areaIndex (4,5,8),true,(7127/50000)⟩⟩,
   .regular ⟨.polynomial 131,[750, 731, 53, 735, 25],⟨areaIndex (2,7,9),true,(40689/200000)⟩⟩, .regular ⟨.polynomial 88,[43, 732, 736, 8, 19],⟨areaIndex (4,5,7),true,(220989/1000000)⟩⟩,
   .regular ⟨.polynomial 162,[774, 5, 772, 14, 26],⟨areaIndex (0,2,8),true,(342463/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 757, 753, 9, 19, 766, 41],⟨areaIndex (1,4,6),true,(100741/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(100741/500000)⟩, ⟨areaIndex (0,2,8),true,(342463/1000000)⟩, ⟨areaIndex (4,5,7),true,(220989/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(40689/200000)⟩, ⟨areaIndex (4,5,8),true,(7127/50000)⟩, ⟨areaIndex (4,7,8),true,(3663/25000)⟩,
   ⟨areaIndex (4,5,7),true,(13421/62500)⟩, ⟨areaIndex (2,4,8),true,(12243/40000)⟩, ⟨areaIndex (1,4,9),true,(149051/200000)⟩,
   ⟨areaIndex (0,2,4),true,(725783/1000000)⟩, ⟨areaIndex (0,1,6),true,(3441/25000)⟩, ⟨areaIndex (5,6,7),true,(215709/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 41,[74, 56, 8, 783, 773, 767, 37],⟨areaIndex (0,1,9),true,(45321/100000)⟩⟩, .regular ⟨.polynomial 41,[75, 57, 9, 784, 774, 768, 730],⟨areaIndex (2,4,6),true,(75441/200000)⟩⟩,
   .regular ⟨.polynomial 42,[76, 5, 775, 20, 1, 756, 719],⟨areaIndex (0,2,7),true,(103459/200000)⟩⟩, .regular ⟨.polynomial 45,[24, 8, 21, 777, 0, 762, 17],⟨areaIndex (0,1,7),true,(403163/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 9, 22, 778, 1, 763, 37],⟨areaIndex (2,4,8),true,(15909/50000)⟩⟩, .regular ⟨.polynomial 96,[712, 54, 766],⟨areaIndex (0,1,3),false,(620393/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 780, 1],⟨areaIndex (0,2,4),true,(753643/1000000)⟩⟩, .regular ⟨.polynomial 59,[774, 7, 5],⟨areaIndex (1,2,4),true,(671687/1000000)⟩⟩,
   .regular ⟨.polynomial 163,[59, 65, 10],⟨areaIndex (2,4,7),true,(12491/125000)⟩⟩, .regular ⟨.polynomial 63,[4, 760, 13],⟨areaIndex (2,4,5),true,(13843/25000)⟩⟩,
   .regular ⟨.polynomial 69,[0],⟨areaIndex (2,3,4),false,(11157/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[5, 771, 788, 7, 4, 3, 0],⟨areaIndex (2,4,7),false,(98817/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(98817/1000000)⟩, ⟨areaIndex (2,3,4),false,(11157/25000)⟩, ⟨areaIndex (2,4,5),true,(13843/25000)⟩,
   ⟨areaIndex (2,4,7),true,(12491/125000)⟩, ⟨areaIndex (1,2,4),true,(671687/1000000)⟩, ⟨areaIndex (0,2,4),true,(753643/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(620393/1000000)⟩, ⟨areaIndex (2,4,8),true,(15909/50000)⟩, ⟨areaIndex (0,1,7),true,(403163/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103459/200000)⟩, ⟨areaIndex (2,4,6),true,(75441/200000)⟩, ⟨areaIndex (0,1,9),true,(45321/100000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,4,7)) (low := (12491/125000))
    (high := (98817/1000000)) hb60
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmplmmStage0
