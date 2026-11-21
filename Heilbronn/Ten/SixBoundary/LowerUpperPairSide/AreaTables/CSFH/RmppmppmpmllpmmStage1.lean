module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12087/100000),(207043/1000000)), ((107379/1000000),(6049/15625)), ((98677/125000),(874799/1000000)), ((651693/1000000),(906027/1000000)), ((98677/125000),(874799/1000000)), ((913827/1000000),(1)), ((144921/1000000),(288039/1000000)), ((74371/200000),(515971/1000000)), ((525821/1000000),(78203/100000)), ((20063/62500),(568569/1000000)), ((8929/40000),(679461/2000000)), ((739631/1000000),(886023/1000000)), ((93/100),(1)), ((163227/1000000),(417561/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (6,8,9),false,(240148487819/500000000000)⟩, ⟨areaIndex (5,6,9),false,(543737357681/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(3713985647/5000000000)⟩,
   ⟨areaIndex (4,5,7),false,(37123845163/62500000000)⟩, ⟨areaIndex (4,5,6),false,(109900123571/200000000000)⟩, ⟨areaIndex (3,5,9),false,(74937811/100000000)⟩,
   ⟨areaIndex (2,4,9),false,(26323/125000)⟩, ⟨areaIndex (2,4,8),false,(325787/500000)⟩, ⟨areaIndex (2,4,5),false,(874799/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(48881811/312500000)⟩, ⟨areaIndex (2,3,5),false,(115727026279/125000000000)⟩, ⟨areaIndex (1,8,9),false,(771973541241/1000000000000)⟩,
   ⟨areaIndex (1,5,8),false,(327491763717/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(874799/1000000)⟩, ⟨areaIndex (1,3,9),false,(1657597197/2500000000)⟩,
   ⟨areaIndex (1,2,4),false,(38371/50000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(30227914347/40000000000)⟩,
   ⟨areaIndex (0,5,9),false,(87913/100000)⟩, ⟨areaIndex (0,5,8),false,(59733454893/200000000000)⟩, ⟨areaIndex (0,5,6),false,(25322372607/100000000000)⟩,
   ⟨areaIndex (0,4,9),false,(105711588311/125000000000)⟩, ⟨areaIndex (0,4,8),false,(473111284997/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(76906204487/100000000000)⟩,
   ⟨areaIndex (0,3,9),false,(1857/2500)⟩, ⟨areaIndex (0,3,5),false,(87913/100000)⟩, ⟨areaIndex (0,2,8),false,(355209152391/500000000000)⟩,
   ⟨areaIndex (0,2,6),false,(380449233629/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(102314188027/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(111175086201/400000000000)⟩, ⟨areaIndex (4,6,9),true,(360068251439/1000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(326562169429/1000000000000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(899371/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(98677/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(125201/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(730642825599/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(899386860721/2000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(12692898309/15625000000)⟩, ⟨areaIndex (1,3,4),true,(171028155099/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(10057/25000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(197214823/1250000000)⟩,
   ⟨areaIndex (0,5,7),true,(11613808427/31250000000)⟩, ⟨areaIndex (0,4,9),true,(276644537059/500000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(22087/31250)⟩, ⟨areaIndex (0,3,4),true,(22685811973/125000000000)⟩,
   ⟨areaIndex (0,2,9),true,(18230799189/125000000000)⟩, ⟨areaIndex (0,2,8),true,(466650662283/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(198833351743/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(2179478899/3906250000)⟩, ⟨areaIndex (0,2,4),true,(98677/125000)⟩, ⟨areaIndex (0,1,9),true,(116957352303/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(177869242917/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (6,8,9) false false
      [((-1),[10, 13]), ((1),[7, 10]), ((1),[6, 13]), ((1),[11, 12]), ((-1),[6, 11]), ((-1),[7, 12])] (240148487819/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (543737357681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (3713985647/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (37123845163/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (109900123571/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (74937811/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26323/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (325787/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (874799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (48881811/312500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (115727026279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (771973541241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (327491763717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (874799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1657597197/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (38371/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (30227914347/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (59733454893/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (25322372607/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (105711588311/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) true false
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (473111284997/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (76906204487/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1857/2500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87913/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (355209152391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true false
      [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6])] (380449233629/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (102314188027/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (111175086201/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,6,9) true true
      [((-1),[6, 13]), ((1),[6]), ((1),[4, 13]), ((1),[7, 12]), ((-1),[4, 7]), ((-1),[12])] (360068251439/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,6) true true
      [((1),[4, 7]), ((1),[5, 6]), ((-1),[4, 5]), ((-1),[6])] (326562169429/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (899371/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (125201/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (730642825599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (899386860721/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (12692898309/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (171028155099/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (10057/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (197214823/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (11613808427/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (276644537059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (22087/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (22685811973/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (18230799189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (466650662283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (198833351743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (2179478899/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (98677/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (116957352303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (177869242917/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,8,9)]), ((1),[(0,6,7)]), ((1),[(6,7,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 8 0 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,6,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,5,6,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,4,5,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,4,6,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,4,5,6,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 2 1 3 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 2 1 3 5 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 6 1 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 6 1 4 5 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 6 2 4 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 6 3 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 6 4 5 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 9 1 3 5 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 9 2 5 7 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 3 0 4 5 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 5 6 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 6 7 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 0 4 5 6

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 4 0 1 3 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 8 1 3 6 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 0 1 4 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 9 0 4 6 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 6 7 0 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 1 4 5 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 8 9 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,4,6)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,6,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,5,6,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,6,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,6,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,3,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (4,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (4,5,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,6,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (5,6,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (6,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(0,4,5)]), ((-1),[(0,6,8)]), ((-1),[(5,6,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 0 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,4,8) 6

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (0,5,7) 6

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,7,8) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,4,6,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨0,4,6,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,4,6⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,0,5,6,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 4 1 3 5 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 4 1 3 6 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 5 7 0 4 6 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 7 8 0 2 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 7 9 0 3 4 5

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 7 9 0 4 6 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,4,7,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,5,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 31],⟨areaIndex (0,6,7),false,(19481/125000)⟩⟩, .regular ⟨.polynomial 1,[40, 38, 33],⟨areaIndex (4,5,9),true,(463937/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 41, 34],⟨areaIndex (4,8,9),false,(278399/500000)⟩⟩, .regular ⟨.polynomial 2,[87, 74, 85, 82, 30],⟨areaIndex (0,1,4),true,(26963/125000)⟩⟩,
   .regular ⟨.polynomial 3,[83, 70, 80, 75, 26],⟨areaIndex (0,2,6),true,(123453/500000)⟩⟩, .regular ⟨.polynomial 4,[83, 71, 0, 73, 31],⟨areaIndex (0,5,6),true,(127873/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 0, 79, 77, 29],⟨areaIndex (0,3,6),true,(28911/250000)⟩⟩, .regular ⟨.polynomial 6,[80, 73, 0, 75, 27],⟨areaIndex (0,3,8),true,(82907/250000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 74, 79, 76, 28],⟨areaIndex (0,4,8),true,(12513/40000)⟩⟩, .regular ⟨.polynomial 7,[81, 75, 80, 77, 31],⟨areaIndex (0,5,6),true,(167433/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 75, 80, 76, 32],⟨areaIndex (0,6,9),true,(12259/50000)⟩⟩, .regular ⟨.polynomial 9,[66, 59, 65, 63, 17],⟨areaIndex (2,3,7),true,(96363/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(96363/1000000)⟩, ⟨areaIndex (0,6,9),true,(12259/50000)⟩, ⟨areaIndex (0,5,6),true,(167433/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12513/40000)⟩, ⟨areaIndex (0,3,8),true,(82907/250000)⟩, ⟨areaIndex (0,3,6),true,(28911/250000)⟩,
   ⟨areaIndex (0,5,6),true,(127873/1000000)⟩, ⟨areaIndex (0,2,6),true,(123453/500000)⟩, ⟨areaIndex (0,1,4),true,(26963/125000)⟩,
   ⟨areaIndex (4,8,9),false,(278399/500000)⟩, ⟨areaIndex (4,5,9),true,(463937/1000000)⟩, ⟨areaIndex (0,6,7),false,(19481/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[65, 61, 64, 62, 19],⟨areaIndex (2,5,7),true,(31487/250000)⟩⟩, .regular ⟨.polynomial 11,[92, 59, 85, 68, 21],⟨areaIndex (0,3,4),true,(11453/62500)⟩⟩,
   .regular ⟨.polynomial 12,[87, 48, 83, 56, 33],⟨areaIndex (3,5,7),true,(335803/1000000)⟩⟩, .regular ⟨.polynomial 13,[88, 47, 82, 57, 20],⟨areaIndex (0,5,8),true,(173841/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[89, 48, 83, 58, 35],⟨areaIndex (3,5,9),true,(21809/50000)⟩⟩, .regular ⟨.polynomial 14,[89, 51, 86, 56, 36],⟨areaIndex (4,5,7),true,(331823/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 52, 5, 57, 21],⟨areaIndex (2,5,8),true,(143319/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 51, 84, 61, 38],⟨areaIndex (3,8,9),true,(319363/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 52, 85, 59, 39],⟨areaIndex (4,8,9),true,(78377/250000)⟩⟩, .regular ⟨.polynomial 17,[40, 18, 12, 53, 86],⟨areaIndex (4,5,8),false,(98851/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 51, 87, 53, 22],⟨areaIndex (0,7,9),true,(181853/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 54, 64, 56, 24],⟨areaIndex (3,7,9),true,(122323/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122323/1000000)⟩, ⟨areaIndex (0,7,9),true,(181853/1000000)⟩, ⟨areaIndex (4,5,8),false,(98851/500000)⟩,
   ⟨areaIndex (4,8,9),true,(78377/250000)⟩, ⟨areaIndex (3,8,9),true,(319363/1000000)⟩, ⟨areaIndex (2,5,8),true,(143319/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(331823/1000000)⟩, ⟨areaIndex (3,5,9),true,(21809/50000)⟩, ⟨areaIndex (0,5,8),true,(173841/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(335803/1000000)⟩, ⟨areaIndex (0,3,4),true,(11453/62500)⟩, ⟨areaIndex (2,5,7),true,(31487/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[22, 55, 62, 57, 25],⟨areaIndex (4,7,9),true,(17617/125000)⟩⟩, .regular ⟨.polynomial 21,[87, 102, 70, 109, 85, 104, 53],⟨areaIndex (1,4,7),true,(70903/500000)⟩⟩,
   .regular ⟨.polynomial 22,[87, 103, 11, 110, 86, 104, 54],⟨areaIndex (1,5,7),true,(298883/1000000)⟩⟩, .regular ⟨.polynomial 23,[89, 17, 73, 109, 88, 98, 40],⟨areaIndex (0,3,6),true,(128981/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 110, 1, 99, 2, 18, 41],⟨areaIndex (0,6,7),true,(94191/1000000)⟩⟩, .regular ⟨.polynomial 25,[82, 95, 68, 24, 10, 100, 36],⟨areaIndex (0,5,6),true,(168371/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 96, 64, 2, 72, 1, 50],⟨areaIndex (3,7,8),true,(205291/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 97, 65, 102, 70, 2, 51],⟨areaIndex (4,7,8),true,(38123/200000)⟩⟩,
   .regular ⟨.polynomial 28,[93, 9, 17, 112, 92, 99, 56],⟨areaIndex (1,5,7),true,(338643/1000000)⟩⟩, .regular ⟨.polynomial 29,[67, 108, 82, 100, 14, 10, 50],⟨areaIndex (2,5,7),true,(34461/250000)⟩⟩,
   .regular ⟨.polynomial 30,[74, 117, 4, 96, 105, 95, 57],⟨areaIndex (1,3,6),true,(52801/250000)⟩⟩, .regular ⟨.polynomial 31,[66, 96, 68, 0, 70, 95, 49],⟨areaIndex (5,6,7),true,(182699/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(182699/1000000)⟩, ⟨areaIndex (1,3,6),true,(52801/250000)⟩, ⟨areaIndex (2,5,7),true,(34461/250000)⟩,
   ⟨areaIndex (1,5,7),true,(338643/1000000)⟩, ⟨areaIndex (4,7,8),true,(38123/200000)⟩, ⟨areaIndex (3,7,8),true,(205291/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(168371/1000000)⟩, ⟨areaIndex (0,6,7),true,(94191/1000000)⟩, ⟨areaIndex (0,3,6),true,(128981/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(298883/1000000)⟩, ⟨areaIndex (1,4,7),true,(70903/500000)⟩, ⟨areaIndex (4,7,9),true,(17617/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[65, 1, 66, 96, 67, 95, 50],⟨areaIndex (6,7,8),true,(131833/1000000)⟩⟩, .regular ⟨.polynomial 33,[77, 118, 7, 11, 108, 4, 60],⟨areaIndex (1,6,7),true,(55743/500000)⟩⟩,
   .regular ⟨.polynomial 34,[121, 90, 98, 117, 119, 93, 53],⟨areaIndex (0,3,7),true,(132393/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 5, 84, 117, 0, 92, 49],⟨areaIndex (0,4,7),true,(98109/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 74, 2, 82, 100, 76, 52],⟨areaIndex (3,6,7),true,(59023/500000)⟩⟩, .regular ⟨.polynomial 37,[37, 76, 112, 97, 123, 39, 59],⟨areaIndex (1,4,6),true,(190949/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[113, 74, 108, 40, 33, 77, 60],⟨areaIndex (4,6,8),true,(79097/500000)⟩⟩, .regular ⟨.polynomial 39,[29, 7, 89, 14, 115, 2, 68],⟨areaIndex (4,6,7),true,(141233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[102, 75, 101, 19, 2, 77, 48],⟨areaIndex (1,7,9),true,(179827/1000000)⟩⟩, .regular ⟨.polynomial 41,[128, 74, 105, 110, 126, 25, 56],⟨areaIndex (0,3,7),true,(35877/250000)⟩⟩,
   .regular ⟨.polynomial 42,[125, 73, 117],⟨areaIndex (2,4,6),true,(250983/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 24, 23],⟨areaIndex (0,3,9),true,(111921/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(111921/250000)⟩, ⟨areaIndex (2,4,6),true,(250983/500000)⟩, ⟨areaIndex (0,3,7),true,(35877/250000)⟩,
   ⟨areaIndex (1,7,9),true,(179827/1000000)⟩, ⟨areaIndex (4,6,7),true,(141233/1000000)⟩, ⟨areaIndex (4,6,8),true,(79097/500000)⟩,
   ⟨areaIndex (1,4,6),true,(190949/1000000)⟩, ⟨areaIndex (3,6,7),true,(59023/500000)⟩, ⟨areaIndex (0,4,7),true,(98109/500000)⟩,
   ⟨areaIndex (0,3,7),true,(132393/1000000)⟩, ⟨areaIndex (1,6,7),true,(55743/500000)⟩, ⟨areaIndex (6,7,8),true,(131833/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 44,[119, 114, 5],⟨areaIndex (0,4,8),true,(172097/500000)⟩⟩, .regular ⟨.polynomial 45,[19, 20, 13],⟨areaIndex (0,5,7),true,(445261/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 116, 13],⟨areaIndex (0,7,8),true,(19939/62500)⟩⟩, .regular ⟨.polynomial 47,[50, 40, 82],⟨areaIndex (0,7,9),true,(45583/250000)⟩⟩,
   .regular ⟨.polynomial 48,[61, 99, 32],⟨areaIndex (2,3,8),true,(441941/1000000)⟩⟩, .regular ⟨.polynomial 49,[95, 22, 87],⟨areaIndex (3,5,7),true,(391291/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[96, 34, 86],⟨areaIndex (3,5,9),true,(505363/1000000)⟩⟩, .regular ⟨.polynomial 51,[94, 23, 89],⟨areaIndex (4,5,7),true,(75323/200000)⟩⟩,
   .regular ⟨.polynomial 52,[95, 35, 88],⟨areaIndex (4,5,9),true,(124877/250000)⟩⟩, .regular ⟨.polynomial 53,[13, 32, 88],⟨areaIndex (4,6,9),true,(375169/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 91, 89],⟨areaIndex (5,6,9),true,(368699/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 90, 88],⟨areaIndex (6,8,9),true,(317833/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(317833/1000000)⟩, ⟨areaIndex (5,6,9),true,(368699/1000000)⟩, ⟨areaIndex (4,6,9),true,(375169/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(124877/250000)⟩, ⟨areaIndex (4,5,7),true,(75323/200000)⟩, ⟨areaIndex (3,5,9),true,(505363/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(391291/1000000)⟩, ⟨areaIndex (2,3,8),true,(441941/1000000)⟩, ⟨areaIndex (0,7,9),true,(45583/250000)⟩,
   ⟨areaIndex (0,7,8),true,(19939/62500)⟩, ⟨areaIndex (0,5,7),true,(445261/1000000)⟩, ⟨areaIndex (0,4,8),true,(172097/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 56,[132],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 57,[107],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[85, 101, 46, 13, 16, 107, 8],⟨areaIndex (3,7,8),true,(7269/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,7, true⟩,[86, 102, 47, 14, 23, 7],⟨areaIndex (4,7,8),true,(96141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,8), 6,0,5, true⟩,[86, 21, 130, 135, 136, 48],⟨areaIndex (0,5,6),true,(5331/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,8), 6,4,5, true⟩,[87, 22, 131, 136, 88, 43],⟨areaIndex (4,5,6),false,(252787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,8), 6,4,9, false⟩,[88, 23, 132, 137, 87, 63],⟨areaIndex (4,6,9),false,(311333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,8), 6,5,9, false⟩,[89, 24, 133, 138, 85, 10, 99],⟨areaIndex (5,6,9),false,(417037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,8), 6,8,9, false⟩,[90, 25, 134, 139, 85, 47],⟨areaIndex (6,8,9),false,(15879/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[90, 44, 17, 29, 153, 133, 132],⟨areaIndex (1,2,7),true,(159681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,9, true⟩,[88, 11, 59, 5, 88],⟨areaIndex (0,6,9),false,(339839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[89, 104, 19, 21, 150, 124, 77],⟨areaIndex (2,4,7),true,(51301/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(51301/500000)⟩, ⟨areaIndex (0,6,9),false,(339839/1000000)⟩, ⟨areaIndex (1,2,7),true,(159681/1000000)⟩,
   ⟨areaIndex (6,8,9),false,(15879/40000)⟩, ⟨areaIndex (5,6,9),false,(417037/1000000)⟩, ⟨areaIndex (4,6,9),false,(311333/500000)⟩,
   ⟨areaIndex (4,5,6),false,(252787/500000)⟩, ⟨areaIndex (0,5,6),true,(5331/31250)⟩, ⟨areaIndex (4,7,8),true,(96141/500000)⟩,
   ⟨areaIndex (3,7,8),true,(7269/31250)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[90, 105, 20, 22, 24, 17],⟨areaIndex (3,7,9),true,(152171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[91, 106, 21, 23, 143, 16],⟨areaIndex (4,7,9),true,(10133/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 6,3,4, false⟩,[91, 14, 63, 140, 60, 118, 117],⟨areaIndex (3,4,6),true,(32739/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 6,4,5, false⟩,[92, 15, 64, 141, 147, 114, 18],⟨areaIndex (4,5,6),true,(98949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[93, 105, 24, 25, 62, 120, 119],⟨areaIndex (3,4,7),true,(52053/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 65, 137, 7, 73, 156, 63],⟨areaIndex (0,4,7),true,(33623/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[94, 66, 138, 8, 36, 31, 3],⟨areaIndex (4,6,7),true,(189003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[93, 6, 34, 139, 161, 51, 68],⟨areaIndex (0,6,7),true,(124103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[93, 4, 137, 38, 140, 3, 26],⟨areaIndex (3,6,7),true,(15929/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[19, 123, 62, 28, 160, 67, 104],⟨areaIndex (0,4,8),false,(14337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[20, 124, 63, 29, 157, 106, 100],⟨areaIndex (0,8,9),false,(188123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[21, 125, 64, 30, 138, 91],⟨areaIndex (2,4,8),false,(627087/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(627087/1000000)⟩, ⟨areaIndex (0,8,9),false,(188123/250000)⟩, ⟨areaIndex (0,4,8),false,(14337/31250)⟩,
   ⟨areaIndex (3,6,7),true,(15929/100000)⟩, ⟨areaIndex (0,6,7),true,(124103/1000000)⟩, ⟨areaIndex (4,6,7),true,(189003/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(33623/125000)⟩, ⟨areaIndex (3,4,7),true,(52053/500000)⟩, ⟨areaIndex (4,5,6),true,(98949/250000)⟩,
   ⟨areaIndex (3,4,6),true,(32739/250000)⟩, ⟨areaIndex (4,7,9),true,(10133/62500)⟩, ⟨areaIndex (3,7,9),true,(152171/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[22, 126, 65, 31, 137, 130],⟨areaIndex (4,5,8),true,(47819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[93, 0, 66, 136, 24, 157],⟨areaIndex (0,5,8),true,(18957/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 22, 135, 14, 139, 67],⟨areaIndex (2,5,7),true,(140523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,6, true⟩,[90, 121, 23, 2, 158, 107, 7],⟨areaIndex (0,6,8),false,(69131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[91, 122, 24, 3, 141, 1],⟨areaIndex (2,5,8),true,(5849/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,6, false⟩,[91, 121, 68, 4, 13, 30],⟨areaIndex (5,6,8),true,(48513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,0,1, false⟩,[23, 121, 16, 11, 86, 172, 170],⟨areaIndex (0,1,7),true,(59299/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,3, false⟩,[23, 122, 124, 55, 164, 63, 115],⟨areaIndex (0,3,7),false,(56283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,4, false⟩,[24, 123, 125, 56, 164, 163, 113],⟨areaIndex (0,4,7),false,(293009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,5, false⟩,[25, 124, 126, 57, 113, 111],⟨areaIndex (0,5,7),false,(108701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,0,6, false⟩,[26, 125, 127, 58, 29, 23],⟨areaIndex (0,6,7),false,(37557/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,0,8, false⟩,[27, 126, 128, 59, 9, 7, 12],⟨areaIndex (0,7,8),false,(405437/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(405437/1000000)⟩, ⟨areaIndex (0,6,7),false,(37557/250000)⟩, ⟨areaIndex (0,5,7),false,(108701/200000)⟩,
   ⟨areaIndex (0,4,7),false,(293009/1000000)⟩, ⟨areaIndex (0,3,7),false,(56283/250000)⟩, ⟨areaIndex (0,1,7),true,(59299/500000)⟩,
   ⟨areaIndex (5,6,8),true,(48513/500000)⟩, ⟨areaIndex (2,5,8),true,(5849/40000)⟩, ⟨areaIndex (0,6,8),false,(69131/500000)⟩,
   ⟨areaIndex (2,5,7),true,(140523/1000000)⟩, ⟨areaIndex (0,5,8),true,(18957/100000)⟩, ⟨areaIndex (4,5,8),true,(47819/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,9), 7,2,4, false⟩,[28, 127, 129, 60, 149, 49, 102],⟨areaIndex (2,4,7),true,(171317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,4,5, true⟩,[29, 128, 130, 61, 31, 99],⟨areaIndex (4,5,7),false,(524251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,4,9, true⟩,[30, 129, 131, 62, 41, 40],⟨areaIndex (4,7,9),true,(97527/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,5,6, true⟩,[31, 130, 132, 63, 31],⟨areaIndex (5,6,7),false,(231037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[31, 129, 131, 63, 89, 165],⟨areaIndex (0,7,9),true,(220023/1000000)⟩⟩, .regular ⟨.polynomial 58,[167, 11],⟨areaIndex (0,4,5),true,(174219/250000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 133],⟨areaIndex (0,8,9),true,(723953/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 174, 169],⟨areaIndex (4,6,8),false,(17049/62500)⟩⟩,
   .regular ⟨.polynomial 60,[26, 3, 5],⟨areaIndex (0,4,9),true,(684061/1000000)⟩⟩, .regular ⟨.polynomial 61,[40, 25, 69],⟨areaIndex (0,5,7),true,(238697/500000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 172, 69],⟨areaIndex (0,7,8),true,(43617/125000)⟩⟩, .regular ⟨.polynomial 63,[149, 44, 141],⟨areaIndex (3,5,7),true,(26163/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(26163/62500)⟩, ⟨areaIndex (0,7,8),true,(43617/125000)⟩, ⟨areaIndex (0,5,7),true,(238697/500000)⟩,
   ⟨areaIndex (0,4,9),true,(684061/1000000)⟩, ⟨areaIndex (4,6,8),false,(17049/62500)⟩, ⟨areaIndex (0,8,9),true,(723953/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(174219/250000)⟩, ⟨areaIndex (0,7,9),true,(220023/1000000)⟩, ⟨areaIndex (5,6,7),false,(231037/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(97527/500000)⟩, ⟨areaIndex (4,5,7),false,(524251/1000000)⟩, ⟨areaIndex (2,4,7),true,(171317/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 64,[10, 23, 142],⟨areaIndex (4,7,8),false,(335613/1000000)⟩⟩, .regular ⟨.polynomial 65,[191, 31, 18, 180, 14],⟨areaIndex (0,1,4),true,(3749/15625)⟩⟩,
   .regular ⟨.polynomial 66,[181, 3, 32, 176, 28],⟨areaIndex (0,6,7),true,(62629/500000)⟩⟩, .regular ⟨.polynomial 8,[182, 8, 6, 177, 40],⟨areaIndex (0,4,8),true,(77063/200000)⟩⟩,
   .regular ⟨.polynomial 8,[183, 9, 7, 178, 30],⟨areaIndex (0,6,9),true,(142709/500000)⟩⟩, .regular ⟨.polynomial 10,[166, 162, 16, 24, 29],⟨areaIndex (2,5,7),true,(78511/500000)⟩⟩,
   .regular ⟨.polynomial 67,[36, 158, 2, 37, 5],⟨areaIndex (0,3,4),true,(9703/50000)⟩⟩, .regular ⟨.polynomial 68,[54, 30, 13, 26, 123],⟨areaIndex (0,5,8),true,(48089/250000)⟩⟩,
   .regular ⟨.polynomial 69,[55, 150, 0, 2, 22],⟨areaIndex (2,5,8),true,(43581/250000)⟩⟩, .regular ⟨.polynomial 70,[15, 9, 11, 163, 142],⟨areaIndex (4,5,7),true,(382327/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[171, 160, 1, 164, 56],⟨areaIndex (4,5,8),true,(98817/1000000)⟩⟩, .regular ⟨.polynomial 72,[28, 42, 41, 179, 27],⟨areaIndex (1,4,7),true,(165957/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(165957/1000000)⟩, ⟨areaIndex (4,5,8),true,(98817/1000000)⟩, ⟨areaIndex (4,5,7),true,(382327/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(43581/250000)⟩, ⟨areaIndex (0,5,8),true,(48089/250000)⟩, ⟨areaIndex (0,3,4),true,(9703/50000)⟩,
   ⟨areaIndex (2,5,7),true,(78511/500000)⟩, ⟨areaIndex (0,6,9),true,(142709/500000)⟩, ⟨areaIndex (0,4,8),true,(77063/200000)⟩,
   ⟨areaIndex (0,6,7),true,(62629/500000)⟩, ⟨areaIndex (0,1,4),true,(3749/15625)⟩, ⟨areaIndex (4,7,8),false,(335613/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[29, 2, 14, 0, 27],⟨areaIndex (1,5,7),true,(21257/50000)⟩⟩, .regular ⟨.polynomial 74,[30, 42, 10, 1, 28],⟨areaIndex (1,6,7),true,(29489/200000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 153, 11, 155, 22],⟨areaIndex (0,7,9),true,(242587/1000000)⟩⟩, .regular ⟨.polynomial 76,[15, 154, 42, 156, 23],⟨areaIndex (3,7,9),true,(116311/500000)⟩⟩,
   .regular ⟨.polynomial 77,[1, 156, 21, 157, 142],⟨areaIndex (7,8,9),true,(51123/500000)⟩⟩, .regular ⟨.polynomial 18,[12, 0, 22, 156, 56],⟨areaIndex (0,7,9),true,(121557/500000)⟩⟩,
   .regular ⟨.polynomial 78,[18, 16, 5, 11, 186, 24, 33],⟨areaIndex (1,3,5),true,(845541/1000000)⟩⟩, .regular ⟨.polynomial 79,[46, 17, 5, 12, 187, 198, 34],⟨areaIndex (1,3,6),true,(32201/125000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 1, 161, 0, 69, 188, 142],⟨areaIndex (5,6,7),true,(103223/500000)⟩⟩, .regular ⟨.polynomial 80,[200, 163, 195, 11, 17, 0, 35],⟨areaIndex (4,6,8),true,(56923/250000)⟩⟩,
   .regular ⟨.polynomial 81,[138, 34, 209, 164, 28, 179, 69],⟨areaIndex (4,7,8),false,(311889/1000000)⟩⟩, .regular ⟨.polynomial 82,[16, 164, 177, 5, 29, 7, 156],⟨areaIndex (4,7,9),true,(230643/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(230643/1000000)⟩, ⟨areaIndex (4,7,8),false,(311889/1000000)⟩, ⟨areaIndex (4,6,8),true,(56923/250000)⟩,
   ⟨areaIndex (5,6,7),true,(103223/500000)⟩, ⟨areaIndex (1,3,6),true,(32201/125000)⟩, ⟨areaIndex (1,3,5),true,(845541/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(121557/500000)⟩, ⟨areaIndex (7,8,9),true,(51123/500000)⟩, ⟨areaIndex (3,7,9),true,(116311/500000)⟩,
   ⟨areaIndex (0,7,9),true,(242587/1000000)⟩, ⟨areaIndex (1,6,7),true,(29489/200000)⟩, ⟨areaIndex (1,5,7),true,(21257/50000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 83,[203, 7, 198, 0, 20, 163, 28],⟨areaIndex (0,7,9),true,(30607/125000)⟩⟩, .regular ⟨.polynomial 44,[204, 199, 3],⟨areaIndex (0,4,8),true,(103423/250000)⟩⟩,
   .regular ⟨.polynomial 84,[56, 38, 3],⟨areaIndex (0,4,8),false,(224171/500000)⟩⟩, .regular ⟨.polynomial 84,[57, 1, 39],⟨areaIndex (4,7,8),true,(277239/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[154, 3, 169],⟨areaIndex (0,5,7),false,(270637/500000)⟩⟩, .regular ⟨.polynomial 51,[18, 1, 171],⟨areaIndex (4,5,7),true,(7329/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,8), 6,5,7, false⟩,[3, 8, 204, 209, 1, 0, 172],⟨areaIndex (5,6,7),false,(200133/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),false,(200133/1000000)⟩, ⟨areaIndex (4,5,7),true,(7329/15625)⟩, ⟨areaIndex (0,5,7),false,(270637/500000)⟩,
   ⟨areaIndex (4,7,8),true,(277239/1000000)⟩, ⟨areaIndex (0,4,8),false,(224171/500000)⟩, ⟨areaIndex (0,4,8),true,(103423/250000)⟩,
   ⟨areaIndex (0,7,9),true,(30607/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  exact false_of_endpoints (l := 10) (u := 0)
    (index := areaIndex (5,6,7)) (low := (103223/500000))
    (high := (200133/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpmmStage1
