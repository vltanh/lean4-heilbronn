module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppppmmpp

/-! Scalar-area row `rppmmppppmmpp` of the six-contact BIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars Relation SignedPoly)
open UpperPairSidePair (cost_seed cap_seed zero_seed equation_clause quad_cost_clause signed_clause)
open UpperPairSidePair.ScalarTrace

namespace rppmmppppmmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,6),false,(1444058097206471/2067521128750000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩,
    ⟨areaIndex (0,2,1),false,(893109/4646561)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(279/1000)⟩, ⟨areaIndex (1,6,8),true,(279/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(93/1000)⟩, ⟨areaIndex (5,1,8),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(279/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
    ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (5,1,8) true ((3391848256/6163609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,6) true ((1444058097206471/2067521128750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC053 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC048 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (0,2,1) true ((893109/4646561)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,1) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,5,1) 7)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (3,4,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (3,5,1) 7)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.fan (3,1,8) 7)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.fan (4,1,8) 9)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,0,5,1,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨2,3,5,1,6⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨2,4,1,6,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨2,5,1,6,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨3,0,5,1,6⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨5,4,1,6,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨1,0,2,5,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨1,0,2,5,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨1,2,4,5,9⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨1,2,4,7,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨6,0,2,5,1⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨6,0,3,5,1⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨6,0,3,1,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨6,0,3,1,9⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨6,2,1,7,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨7,0,3,5,1⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨7,2,3,1,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨9,0,2,5,1⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (0,3,5,6))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (0,3,1,6))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.affine (0,3,6,8))

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.affine (2,3,1,6))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (2,4,5,6))

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.affine (2,4,8,9))

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.affine (2,5,1,7))

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.affine (2,1,7,9))

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.affine (3,4,1,7))

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (3,5,1,7))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.affine (3,1,7,8))

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.affine (3,1,8,9))

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.affine (4,5,8,9))

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.affine (4,1,8,9))

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.affine (4,6,8,9))

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.affine (4,7,8,9))

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.affine (1,6,7,8))

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.quad (0,3,8,9) [6] true)

def clause72 : Clause := [(rel72.index facts true).getD []]

def terms73 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply signed_clause hs terms73 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).2
  change 11*sarea (W 0) (W 9) (W 9) ≤ max (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + max (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + max (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 0) (W 9) (W 8) ≤ 3*sarea (W 0) (W 9) (W 8) := by
    have hd : sarea (W 0) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms74 : SignedPoly := [(3,[(1,9,3)]), (5,[(1,9,4)]), (3,[(1,9,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply signed_clause hs terms74 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 9)).2
  change 11*sarea (W 1) (W 9) (W 9) ≤ max (3*sarea (W 1) (W 9) (W 3)) (5*sarea (W 1) (W 9) (W 3)) + max (3*sarea (W 1) (W 9) (W 4)) (5*sarea (W 1) (W 9) (W 4)) + max (3*sarea (W 1) (W 9) (W 8)) (5*sarea (W 1) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 9) (W 3) ≤ 3*sarea (W 1) (W 9) (W 3) := by
    have hd : sarea (W 1) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 9) (W 4) ≤ 5*sarea (W 1) (W 9) (W 4) := by
    have hd : 0 < sarea (W 1) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (1,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 1) (W 9) (W 8) ≤ 3*sarea (W 1) (W 9) (W 8) := by
    have hd : sarea (W 1) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (1,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel75 : Relation := (.fan (0,4,8) 9)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (0,1,9) 7)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.fan (2,4,8) 9)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.fan (4,7,8) 9)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨0,3,4,5,7⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨2,4,5,1,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨2,1,6,7,9⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨3,0,4,1,6⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨3,0,1,6,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨5,0,3,1,7⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.plucker ⟨1,0,3,7,9⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨1,2,3,7,9⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.affine (0,2,4,6))

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.affine (0,3,4,6))

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.affine (0,3,6,7))

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.affine (0,4,1,7))

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.affine (0,4,8,9))

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.affine (0,1,7,8))

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.affine (2,4,5,1))

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.affine (3,4,1,8))

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (4,1,6,7))

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨0,3,5,6,8⟩)

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨7,0,3,1,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.affine (0,2,4,1))

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.affine (0,3,6,9))

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.affine (3,4,8,9))

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.plucker ⟨2,0,4,5,1⟩)

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.plucker ⟨4,5,1,7,8⟩)

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.plucker ⟨5,0,2,1,7⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.plucker ⟨1,3,4,7,8⟩)

def clause121 : Clause := [(rel121.index facts false).getD []]

def rel122 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause122 : Clause := [(rel122.index facts true).getD []]

def rel123 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.affine (0,3,8,9))

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.affine (0,5,1,7))

def clause126 : Clause := [(rel126.index facts true).getD []]

def rel127 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause127 : Clause := [(rel127.index facts true).getD []]

def rel128 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause128 : Clause := [(rel128.index facts false).getD []]

def rel129 : Relation := (.plucker ⟨8,3,5,1,9⟩)

def clause129 : Clause := [(rel129.index facts true).getD []]

def rel130 : Relation := (.affine (0,3,4,8))

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.affine (2,3,7,8))

def clause131 : Clause := [(rel131.index facts false).getD []]

def rel132 : Relation := (.affine (2,1,7,8))

def clause132 : Clause := [(rel132.index facts true).getD []]

def rel133 : Relation := (.affine (3,4,5,1))

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.plucker ⟨1,3,5,7,8⟩)

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause138 : Clause := [(rel138.index facts true).getD []]

def rel139 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause139 : Clause := [(rel139.index facts true).getD []]

def rel140 : Relation := (.affine (3,4,5,8))

def clause140 : Clause := [(rel140.index facts true).getD []]

def rel141 : Relation := (.affine (3,5,8,9))

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.affine (4,5,1,8))

def clause142 : Clause := [(rel142.index facts true).getD []]

def rel143 : Relation := (.plucker ⟨3,0,4,5,7⟩)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨3,0,4,7,8⟩)

def clause144 : Clause := [(rel144.index facts true).getD []]

def rel145 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause145 : Clause := [(rel145.index facts false).getD []]

def rel146 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause146 : Clause := [(rel146.index facts true).getD []]

def rel147 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause147 : Clause := [(rel147.index facts false).getD []]

def rel148 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause148 : Clause := [(rel148.index facts true).getD []]

def rel149 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause149 : Clause := [(rel149.index facts false).getD []]

def rel150 : Relation := (.plucker ⟨9,3,5,1,8⟩)

def clause150 : Clause := [(rel150.index facts false).getD []]

def rel151 : Relation := (.affine (0,5,1,9))

def clause151 : Clause := [(rel151.index facts false).getD []]

def rel152 : Relation := (.affine (0,5,8,9))

def clause152 : Clause := [(rel152.index facts true).getD []]

def rel153 : Relation := (.affine (0,1,8,9))

def clause153 : Clause := [(rel153.index facts true).getD []]

def rel154 : Relation := (.affine (3,5,1,8))

def clause154 : Clause := [(rel154.index facts false).getD []]

def rel155 : Relation := (.affine (4,1,7,8))

def clause155 : Clause := [(rel155.index facts true).getD []]

def rel156 : Relation := (.fan (0,4,1) 7)

def clause156 : Clause := [(rel156.index facts true).getD []]

def rel157 : Relation := (.fan (0,1,8) 7)

def clause157 : Clause := [(rel157.index facts false).getD []]

def rel158 : Relation := (.plucker ⟨0,3,4,5,1⟩)

def clause158 : Clause := [(rel158.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,9) [6] true (by decide +kernel),
    clause73_holds p hs,
    clause74_holds p hs,
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 false (by decide) (by decide +kernel),
    equation_clause hs rel122 true (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 true (by decide) (by decide +kernel),
    equation_clause hs rel127 true (by decide) (by decide +kernel),
    equation_clause hs rel128 false (by decide) (by decide +kernel),
    equation_clause hs rel129 true (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 false (by decide) (by decide +kernel),
    equation_clause hs rel132 true (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 true (by decide) (by decide +kernel),
    equation_clause hs rel139 true (by decide) (by decide +kernel),
    equation_clause hs rel140 true (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 true (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 true (by decide) (by decide +kernel),
    equation_clause hs rel145 false (by decide) (by decide +kernel),
    equation_clause hs rel146 true (by decide) (by decide +kernel),
    equation_clause hs rel147 false (by decide) (by decide +kernel),
    equation_clause hs rel148 true (by decide) (by decide +kernel),
    equation_clause hs rel149 false (by decide) (by decide +kernel),
    equation_clause hs rel150 false (by decide) (by decide +kernel),
    equation_clause hs rel151 false (by decide) (by decide +kernel),
    equation_clause hs rel152 true (by decide) (by decide +kernel),
    equation_clause hs rel153 true (by decide) (by decide +kernel),
    equation_clause hs rel154 false (by decide) (by decide +kernel),
    equation_clause hs rel155 true (by decide) (by decide +kernel),
    equation_clause hs rel156 true (by decide) (by decide +kernel),
    equation_clause hs rel157 false (by decide) (by decide +kernel),
    equation_clause hs rel158 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[30, 94, 56],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[30, 95, 85],⟨areaIndex (3,6,8),false,(126023/500000)⟩⟩,
    ⟨.polynomial 2,[28, 89, 47],⟨areaIndex (0,1,7),false,(12727/40000)⟩⟩, ⟨.polynomial 3,[25, 82, 59],⟨areaIndex (2,1,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[21, 74, 49],⟨areaIndex (2,1,7),false,(43/100)⟩⟩, ⟨.polynomial 5,[16, 63, 52],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 6,[16, 61, 51],⟨areaIndex (3,5,7),false,(43/100)⟩⟩, ⟨.polynomial 7,[15, 62, 45],⟨areaIndex (3,7,8),false,(433419/1000000)⟩⟩,
    ⟨.polynomial 8,[13, 55, 44],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 9,[102, 98, 101, 99, 41],⟨areaIndex (0,7,8),true,(13127/100000)⟩⟩,
    ⟨.polynomial 10,[105, 94, 104, 95, 39],⟨areaIndex (0,1,6),true,(118467/1000000)⟩⟩, ⟨.polynomial 11,[110, 79, 108, 83, 24],⟨areaIndex (0,2,5),true,(61577/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(61577/500000)⟩, ⟨areaIndex (0,1,6),true,(118467/1000000)⟩, ⟨areaIndex (0,7,8),true,(13127/100000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (3,7,8),false,(433419/1000000)⟩, ⟨areaIndex (3,5,7),false,(43/100)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,1,7),false,(43/100)⟩, ⟨areaIndex (2,1,6),false,(3263/10000)⟩,
    ⟨areaIndex (0,1,7),false,(12727/40000)⟩, ⟨areaIndex (3,6,8),false,(126023/500000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[92, 83, 91, 84, 35],⟨areaIndex (2,1,6),true,(6331/62500)⟩⟩, ⟨.polynomial 13,[93, 75, 90, 79, 27],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩,
    ⟨.polynomial 14,[89, 81, 87, 1, 33],⟨areaIndex (2,6,8),true,(93707/1000000)⟩⟩, ⟨.polynomial 15,[87, 79, 86, 81, 30],⟨areaIndex (2,1,6),true,(22863/200000)⟩⟩,
    ⟨.polynomial 16,[112, 72, 110, 73, 46],⟨areaIndex (3,5,6),true,(6433/62500)⟩⟩, ⟨.polynomial 17,[98, 76, 94, 78, 41],⟨areaIndex (3,5,8),true,(186137/1000000)⟩⟩,
    ⟨.polynomial 18,[96, 77, 95, 78, 10],⟨areaIndex (2,3,4),true,(3118/15625)⟩⟩, ⟨.polynomial 18,[97, 78, 96, 79, 43],⟨areaIndex (3,7,8),true,(186137/1000000)⟩⟩,
    ⟨.polynomial 19,[1, 69, 96, 79, 38],⟨areaIndex (3,4,1),true,(383401/1000000)⟩⟩, ⟨.polynomial 20,[2, 69, 95, 80, 39],⟨areaIndex (3,4,7),true,(41067/200000)⟩⟩,
    ⟨.polynomial 21,[1, 69, 80, 71, 33],⟨areaIndex (4,1,9),true,(92703/500000)⟩⟩, ⟨.polynomial 22,[11, 67, 111, 92, 40],⟨areaIndex (0,5,8),true,(72479/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(72479/500000)⟩, ⟨areaIndex (4,1,9),true,(92703/500000)⟩, ⟨areaIndex (3,4,7),true,(41067/200000)⟩,
    ⟨areaIndex (3,4,1),true,(383401/1000000)⟩, ⟨areaIndex (3,7,8),true,(186137/1000000)⟩, ⟨areaIndex (2,3,4),true,(3118/15625)⟩,
    ⟨areaIndex (3,5,8),true,(186137/1000000)⟩, ⟨areaIndex (3,5,6),true,(6433/62500)⟩, ⟨areaIndex (2,1,6),true,(22863/200000)⟩,
    ⟨areaIndex (2,6,8),true,(93707/1000000)⟩, ⟨areaIndex (2,3,9),true,(19519/200000)⟩, ⟨areaIndex (2,1,6),true,(6331/62500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[112, 74, 0, 76, 28],⟨areaIndex (0,4,5),true,(41487/250000)⟩⟩, ⟨.polynomial 23,[113, 75, 1, 77, 53],⟨areaIndex (5,1,8),true,(120637/1000000)⟩⟩,
    ⟨.polynomial 24,[9, 0, 8, 72, 36],⟨areaIndex (5,6,8),true,(52231/500000)⟩⟩, ⟨.polynomial 25,[79, 0, 77, 73, 31],⟨areaIndex (4,5,6),true,(31821/200000)⟩⟩,
    ⟨.polynomial 25,[80, 1, 78, 74, 34],⟨areaIndex (5,1,8),true,(125357/1000000)⟩⟩, ⟨.polynomial 26,[128, 0, 117, 96, 46],⟨areaIndex (0,1,8),true,(333253/1000000)⟩⟩,
    ⟨.polynomial 27,[129, 73, 118, 96, 47],⟨areaIndex (0,1,9),true,(20523/62500)⟩⟩, ⟨.polynomial 28,[111, 69, 98, 86, 39],⟨areaIndex (2,1,7),true,(146087/1000000)⟩⟩,
    ⟨.polynomial 29,[104, 81, 99, 84, 51],⟨areaIndex (5,1,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 30,[105, 10, 99, 85, 52],⟨areaIndex (5,1,9),true,(58701/500000)⟩⟩,
    ⟨.polynomial 31,[110, 72, 2, 83, 48],⟨areaIndex (4,1,7),true,(113569/1000000)⟩⟩, ⟨.polynomial 32,[133, 81, 24, 106, 31],⟨areaIndex (0,5,6),true,(113283/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(113283/1000000)⟩, ⟨areaIndex (4,1,7),true,(113569/1000000)⟩, ⟨areaIndex (5,1,9),true,(58701/500000)⟩,
    ⟨areaIndex (5,1,8),true,(143769/1000000)⟩, ⟨areaIndex (2,1,7),true,(146087/1000000)⟩, ⟨areaIndex (0,1,9),true,(20523/62500)⟩,
    ⟨areaIndex (0,1,8),true,(333253/1000000)⟩, ⟨areaIndex (5,1,8),true,(125357/1000000)⟩, ⟨areaIndex (4,5,6),true,(31821/200000)⟩,
    ⟨areaIndex (5,6,8),true,(52231/500000)⟩, ⟨areaIndex (5,1,8),true,(120637/1000000)⟩, ⟨areaIndex (0,4,5),true,(41487/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[130, 82, 0, 92, 35],⟨areaIndex (3,5,6),true,(114661/1000000)⟩⟩, ⟨.polynomial 34,[131, 77, 121, 93, 35],⟨areaIndex (0,1,6),true,(6863/50000)⟩⟩,
    ⟨.polynomial 34,[132, 78, 122, 94, 37],⟨areaIndex (3,6,8),true,(27183/250000)⟩⟩, ⟨.polynomial 35,[133, 78, 122, 95, 38],⟨areaIndex (3,6,9),true,(27183/250000)⟩⟩,
    ⟨.polynomial 36,[105, 80, 25, 81, 36],⟨areaIndex (6,7,8),true,(53113/500000)⟩⟩, ⟨.polynomial 37,[134, 92, 128, 19, 34],⟨areaIndex (0,4,7),true,(104751/1000000)⟩⟩,
    ⟨.polynomial 38,[135, 87, 129, 97, 39],⟨areaIndex (3,5,7),true,(27183/250000)⟩⟩, ⟨.polynomial 39,[121, 80, 106, 98, 38],⟨areaIndex (3,7,9),true,(120683/1000000)⟩⟩,
    ⟨.polynomial 40,[71, 38, 136, 91, 103],⟨areaIndex (0,8,9),false,(143657/500000)⟩⟩, ⟨.polynomial 41,[122, 94, 112, 104, 53],⟨areaIndex (2,4,8),true,(177241/500000)⟩⟩,
    ⟨.polynomial 42,[0, 82, 113, 93, 51],⟨areaIndex (2,8,9),true,(132959/1000000)⟩⟩, ⟨.polynomial 43,[114, 89, 0, 14, 63],⟨areaIndex (1,8,9),true,(11667/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(11667/125000)⟩, ⟨areaIndex (2,8,9),true,(132959/1000000)⟩, ⟨areaIndex (2,4,8),true,(177241/500000)⟩,
    ⟨areaIndex (0,8,9),false,(143657/500000)⟩, ⟨areaIndex (3,7,9),true,(120683/1000000)⟩, ⟨areaIndex (3,5,7),true,(27183/250000)⟩,
    ⟨areaIndex (0,4,7),true,(104751/1000000)⟩, ⟨areaIndex (6,7,8),true,(53113/500000)⟩, ⟨areaIndex (3,6,9),true,(27183/250000)⟩,
    ⟨areaIndex (3,6,8),true,(27183/250000)⟩, ⟨areaIndex (0,1,6),true,(6863/50000)⟩, ⟨areaIndex (3,5,6),true,(114661/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 44,[145, 14, 17, 116, 61],⟨areaIndex (0,5,9),true,(18447/125000)⟩⟩, ⟨.polynomial 45,[140, 96, 131, 107, 43],⟨areaIndex (0,4,9),true,(29567/125000)⟩⟩,
    ⟨.polynomial 46,[141, 92, 1, 103, 5],⟨areaIndex (3,5,9),true,(138077/1000000)⟩⟩, ⟨.polynomial 47,[1, 3, 20, 98, 42],⟨areaIndex (0,8,9),true,(24031/250000)⟩⟩,
    ⟨.polynomial 48,[38, 99, 5, 110, 46],⟨areaIndex (2,4,9),true,(146597/1000000)⟩⟩, ⟨.polynomial 49,[0, 5, 119, 100, 44],⟨areaIndex (2,8,9),true,(142909/1000000)⟩⟩,
    ⟨.polynomial 50,[120, 96, 0, 20, 69],⟨areaIndex (1,8,9),true,(102731/1000000)⟩⟩, ⟨.polynomial 51,[113, 97, 4, 102, 49],⟨areaIndex (4,5,9),true,(14693/100000)⟩⟩,
    ⟨.polynomial 52,[114, 91, 16, 103, 50],⟨areaIndex (4,6,9),true,(128271/1000000)⟩⟩, ⟨.polynomial 53,[115, 91, 13, 104, 51],⟨areaIndex (4,7,9),true,(13587/100000)⟩⟩,
    ⟨.polynomial 54,[152, 22, 21],⟨areaIndex (0,3,5),true,(20059/62500)⟩⟩, ⟨.polynomial 55,[153, 21, 115],⟨areaIndex (0,3,1),true,(16163/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(16163/50000)⟩, ⟨areaIndex (0,3,5),true,(20059/62500)⟩, ⟨areaIndex (4,7,9),true,(13587/100000)⟩,
    ⟨areaIndex (4,6,9),true,(128271/1000000)⟩, ⟨areaIndex (4,5,9),true,(14693/100000)⟩, ⟨areaIndex (1,8,9),true,(102731/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(142909/1000000)⟩, ⟨areaIndex (2,4,9),true,(146597/1000000)⟩, ⟨areaIndex (0,8,9),true,(24031/250000)⟩,
    ⟨areaIndex (3,5,9),true,(138077/1000000)⟩, ⟨areaIndex (0,4,9),true,(29567/125000)⟩, ⟨areaIndex (0,5,9),true,(18447/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 56,[154, 144, 21],⟨areaIndex (0,3,8),true,(73683/250000)⟩⟩, ⟨.polynomial 57,[140, 45, 117],⟨areaIndex (2,3,1),true,(60063/200000)⟩⟩,
    ⟨.polynomial 58,[137, 133, 34],⟨areaIndex (2,4,5),true,(69021/200000)⟩⟩, ⟨.polynomial 59,[10, 9, 110],⟨areaIndex (2,4,8),true,(191253/500000)⟩⟩,
    ⟨.polynomial 60,[134, 32, 109],⟨areaIndex (2,5,1),true,(332087/1000000)⟩⟩, ⟨.polynomial 61,[33, 78, 102],⟨areaIndex (2,7,9),false,(301831/500000)⟩⟩,
    ⟨.polynomial 62,[44, 121, 31],⟨areaIndex (3,4,1),true,(6436/15625)⟩⟩, ⟨.polynomial 63,[24, 122, 112],⟨areaIndex (3,5,1),true,(73683/250000)⟩⟩,
    ⟨.polynomial 64,[123, 48, 106],⟨areaIndex (3,1,8),true,(372137/1000000)⟩⟩, ⟨.polynomial 65,[0, 63, 14],⟨areaIndex (3,1,9),true,(328607/1000000)⟩⟩,
    ⟨.polynomial 66,[14, 117, 112],⟨areaIndex (4,5,8),true,(33293/100000)⟩⟩, ⟨.polynomial 67,[76, 118, 16],⟨areaIndex (4,1,9),false,(13441/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(13441/25000)⟩, ⟨areaIndex (4,5,8),true,(33293/100000)⟩, ⟨areaIndex (3,1,9),true,(328607/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(372137/1000000)⟩, ⟨areaIndex (3,5,1),true,(73683/250000)⟩, ⟨areaIndex (3,4,1),true,(6436/15625)⟩,
    ⟨areaIndex (2,7,9),false,(301831/500000)⟩, ⟨areaIndex (2,5,1),true,(332087/1000000)⟩, ⟨areaIndex (2,4,8),true,(191253/500000)⟩,
    ⟨areaIndex (2,4,5),true,(69021/200000)⟩, ⟨areaIndex (2,3,1),true,(60063/200000)⟩, ⟨areaIndex (0,3,8),true,(73683/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 68,[15, 119, 107],⟨areaIndex (4,6,8),true,(314271/1000000)⟩⟩, ⟨.polynomial 69,[15, 120, 107],⟨areaIndex (4,7,8),true,(32187/100000)⟩⟩,
    ⟨.polynomial 70,[115, 112, 33],⟨areaIndex (1,6,8),true,(146113/500000)⟩⟩, ⟨.polynomial 71,[86],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 72,[70],⟨areaIndex (0,3,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[170, 35, 67, 80, 79, 78, 77],⟨areaIndex (0,7,9),true,(31901/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[17, 105, 81, 80, 79, 78],⟨areaIndex (0,8,9),false,(7793/31250)⟩⟩, ⟨.polynomial 73,[2, 27],⟨areaIndex (0,4,9),true,(239317/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[61, 16, 83, 82, 81, 80],⟨areaIndex (2,4,9),true,(158743/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[160, 156, 66, 84, 83, 82, 81],⟨areaIndex (2,6,9),true,(11649/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[159, 100, 85, 84, 83, 82],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[95, 91, 86, 85, 84, 83],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(300283/500000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (2,6,9),true,(11649/125000)⟩,
    ⟨areaIndex (2,4,9),true,(158743/1000000)⟩, ⟨areaIndex (0,4,9),true,(239317/1000000)⟩, ⟨areaIndex (0,8,9),false,(7793/31250)⟩,
    ⟨areaIndex (0,7,9),true,(31901/200000)⟩, ⟨areaIndex (0,3,9),true,(302739/1000000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(146113/500000)⟩, ⟨areaIndex (4,7,8),true,(32187/100000)⟩, ⟨areaIndex (4,6,8),true,(314271/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[62, 10, 87, 86, 85, 84],⟨areaIndex (4,7,9),true,(143783/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[17, 137, 52, 88, 87, 86, 85],⟨areaIndex (5,1,9),true,(161863/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[17, 91, 89, 88, 87, 86],⟨areaIndex (1,8,9),false,(231859/1000000)⟩⟩, ⟨.polynomial 74,[17, 32],⟨areaIndex (4,1,9),true,(129401/500000)⟩⟩,
    ⟨.polynomial 75,[8, 36, 135],⟨areaIndex (0,4,8),true,(428441/1000000)⟩⟩, ⟨.polynomial 76,[175, 11, 126],⟨areaIndex (0,1,9),true,(69101/200000)⟩⟩,
    ⟨.polynomial 77,[9, 36, 137],⟨areaIndex (2,4,8),true,(98663/250000)⟩⟩, ⟨.polynomial 8,[3, 138, 36],⟨areaIndex (4,1,8),true,(454533/1000000)⟩⟩,
    ⟨.polynomial 78,[7, 139, 126],⟨areaIndex (4,7,8),true,(329783/1000000)⟩⟩, ⟨.polynomial 79,[17, 180, 186, 68, 124],⟨areaIndex (0,4,7),true,(137323/1000000)⟩⟩,
    ⟨.polynomial 80,[35, 5, 33, 69, 126],⟨areaIndex (0,5,8),true,(235777/1000000)⟩⟩, ⟨.polynomial 81,[19, 179, 189, 6, 124],⟨areaIndex (0,4,6),true,(22297/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(22297/125000)⟩, ⟨areaIndex (0,5,8),true,(235777/1000000)⟩, ⟨areaIndex (0,4,7),true,(137323/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(329783/1000000)⟩, ⟨areaIndex (4,1,8),true,(454533/1000000)⟩, ⟨areaIndex (2,4,8),true,(98663/250000)⟩,
    ⟨areaIndex (0,1,9),true,(69101/200000)⟩, ⟨areaIndex (0,4,8),true,(428441/1000000)⟩, ⟨areaIndex (4,1,9),true,(129401/500000)⟩,
    ⟨areaIndex (1,8,9),false,(231859/1000000)⟩, ⟨areaIndex (5,1,9),true,(161863/1000000)⟩, ⟨areaIndex (4,7,9),true,(143783/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 9,[189, 7, 35, 2, 128],⟨areaIndex (0,7,8),true,(202377/1000000)⟩⟩, ⟨.polynomial 10,[37, 181, 191, 67, 126],⟨areaIndex (0,1,6),true,(69691/500000)⟩⟩,
    ⟨.polynomial 82,[192, 1, 191, 182, 127],⟨areaIndex (0,6,7),true,(102199/1000000)⟩⟩, ⟨.polynomial 12,[37, 170, 178, 34, 122],⟨areaIndex (2,1,6),true,(57401/500000)⟩⟩,
    ⟨.polynomial 83,[37, 167, 9, 35, 119],⟨areaIndex (2,5,8),true,(37417/100000)⟩⟩, ⟨.polynomial 14,[176, 168, 10, 1, 120],⟨areaIndex (2,6,8),true,(55459/500000)⟩⟩,
    ⟨.polynomial 84,[70, 20, 168, 167, 36],⟨areaIndex (2,1,6),true,(12947/100000)⟩⟩, ⟨.polynomial 85,[27, 159, 197, 36, 133],⟨areaIndex (3,4,6),true,(151929/1000000)⟩⟩,
    ⟨.polynomial 86,[198, 35, 43, 160, 134],⟨areaIndex (3,6,8),true,(12301/100000)⟩⟩, ⟨.polynomial 87,[199, 35, 28, 161, 135],⟨areaIndex (3,6,9),true,(116457/1000000)⟩⟩,
    ⟨.polynomial 18,[184, 165, 183, 84, 98],⟨areaIndex (2,3,4),true,(27957/125000)⟩⟩, ⟨.polynomial 88,[31, 14, 13, 166, 134],⟨areaIndex (3,4,7),true,(11999/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(11999/50000)⟩, ⟨areaIndex (2,3,4),true,(27957/125000)⟩, ⟨areaIndex (3,6,9),true,(116457/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(12301/100000)⟩, ⟨areaIndex (3,4,6),true,(151929/1000000)⟩, ⟨areaIndex (2,1,6),true,(12947/100000)⟩,
    ⟨areaIndex (2,6,8),true,(55459/500000)⟩, ⟨areaIndex (2,5,8),true,(37417/100000)⟩, ⟨areaIndex (2,1,6),true,(57401/500000)⟩,
    ⟨areaIndex (0,6,7),true,(102199/1000000)⟩, ⟨areaIndex (0,1,6),true,(69691/500000)⟩, ⟨areaIndex (0,7,8),true,(202377/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 89,[12, 15, 14, 35, 135],⟨areaIndex (4,6,7),true,(70287/500000)⟩⟩, ⟨.polynomial 90,[2, 156, 18, 167, 120],⟨areaIndex (2,4,9),true,(21633/125000)⟩⟩,
    ⟨.polynomial 91,[51, 155, 197, 42, 136],⟨areaIndex (3,5,7),true,(113567/1000000)⟩⟩, ⟨.polynomial 23,[199, 40, 16, 163, 115],⟨areaIndex (0,4,5),true,(208639/1000000)⟩⟩,
    ⟨.polynomial 92,[47, 41, 11, 164, 132],⟨areaIndex (5,1,8),true,(162177/1000000)⟩⟩, ⟨.polynomial 26,[212, 0, 201, 180, 130],⟨areaIndex (0,1,8),true,(84703/250000)⟩⟩,
    ⟨.polynomial 93,[54, 151, 24, 169, 30],⟨areaIndex (0,1,7),true,(2589/25000)⟩⟩, ⟨.polynomial 94,[53, 152, 181, 170, 31],⟨areaIndex (2,1,7),true,(153973/1000000)⟩⟩,
    ⟨.polynomial 29,[51, 24, 183, 168, 135],⟨areaIndex (5,1,8),true,(13599/62500)⟩⟩, ⟨.polynomial 31,[193, 155, 1, 25, 131],⟨areaIndex (4,1,7),true,(36273/250000)⟩⟩,
    ⟨.polynomial 32,[216, 164, 20, 189, 114],⟨areaIndex (0,5,6),true,(29811/250000)⟩⟩, ⟨.polynomial 33,[213, 165, 0, 175, 118],⟨areaIndex (3,5,6),true,(116403/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(116403/1000000)⟩, ⟨areaIndex (0,5,6),true,(29811/250000)⟩, ⟨areaIndex (4,1,7),true,(36273/250000)⟩,
    ⟨areaIndex (5,1,8),true,(13599/62500)⟩, ⟨areaIndex (2,1,7),true,(153973/1000000)⟩, ⟨areaIndex (0,1,7),true,(2589/25000)⟩,
    ⟨areaIndex (0,1,8),true,(84703/250000)⟩, ⟨areaIndex (5,1,8),true,(162177/1000000)⟩, ⟨areaIndex (0,4,5),true,(208639/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113567/1000000)⟩, ⟨areaIndex (2,4,9),true,(21633/125000)⟩, ⟨areaIndex (4,6,7),true,(70287/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 34,[214, 45, 204, 176, 118],⟨areaIndex (0,1,6),true,(7107/50000)⟩⟩, ⟨.polynomial 95,[60, 28, 24, 180, 148],⟨areaIndex (3,7,8),true,(211809/1000000)⟩⟩,
    ⟨.polynomial 96,[61, 156, 25, 175, 114],⟨areaIndex (0,8,9),true,(53333/500000)⟩⟩, ⟨.polynomial 97,[34, 6, 9, 52, 128],⟨areaIndex (0,5,8),true,(11237/40000)⟩⟩,
    ⟨.polynomial 42,[33, 69, 191, 171, 129],⟨areaIndex (2,8,9),true,(14329/100000)⟩⟩, ⟨.polynomial 43,[192, 167, 0, 8, 141],⟨areaIndex (1,8,9),true,(53397/500000)⟩⟩,
    ⟨.polynomial 45,[49, 173, 3, 184, 120],⟨areaIndex (0,4,9),true,(1627/6250)⟩⟩, ⟨.polynomial 98,[50, 161, 49, 180, 48],⟨areaIndex (3,7,9),true,(34477/200000)⟩⟩,
    ⟨.polynomial 47,[1, 2, 38, 175, 56],⟨areaIndex (0,8,9),true,(111473/1000000)⟩⟩, ⟨.polynomial 49,[19, 3, 195, 176, 57],⟨areaIndex (2,8,9),true,(154423/1000000)⟩⟩,
    ⟨.polynomial 49,[20, 4, 196, 177, 47],⟨areaIndex (4,1,9),true,(307271/1000000)⟩⟩, ⟨.polynomial 50,[197, 173, 1, 45, 146],⟨areaIndex (1,8,9),true,(113113/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(113113/1000000)⟩, ⟨areaIndex (4,1,9),true,(307271/1000000)⟩, ⟨areaIndex (2,8,9),true,(154423/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(111473/1000000)⟩, ⟨areaIndex (3,7,9),true,(34477/200000)⟩, ⟨areaIndex (0,4,9),true,(1627/6250)⟩,
    ⟨areaIndex (1,8,9),true,(53397/500000)⟩, ⟨areaIndex (2,8,9),true,(14329/100000)⟩, ⟨areaIndex (0,5,8),true,(11237/40000)⟩,
    ⟨areaIndex (0,8,9),true,(53333/500000)⟩, ⟨areaIndex (3,7,8),true,(211809/1000000)⟩, ⟨areaIndex (0,1,6),true,(7107/50000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 52,[190, 167, 26, 179, 126],⟨areaIndex (4,6,9),true,(133183/1000000)⟩⟩, ⟨.polynomial 53,[191, 167, 5, 180, 127],⟨areaIndex (4,7,9),true,(21093/125000)⟩⟩,
    ⟨.polynomial 99,[3, 176, 181, 48, 47],⟨areaIndex (4,5,9),true,(47043/250000)⟩⟩, ⟨.polynomial 100,[233, 39, 210],⟨areaIndex (0,2,4),true,(45547/125000)⟩⟩,
    ⟨.polynomial 101,[230, 40, 32],⟨areaIndex (0,3,4),true,(84661/200000)⟩⟩, ⟨.polynomial 54,[231, 18, 17],⟨areaIndex (0,3,5),true,(328647/1000000)⟩⟩,
    ⟨.polynomial 55,[232, 17, 194],⟨areaIndex (0,3,1),true,(16407/50000)⟩⟩, ⟨.polynomial 102,[233, 40, 193],⟨areaIndex (0,3,7),true,(288199/1000000)⟩⟩,
    ⟨.polynomial 56,[234, 224, 35],⟨areaIndex (0,3,8),true,(30901/100000)⟩⟩, ⟨.polynomial 103,[47, 26, 23],⟨areaIndex (0,4,1),true,(15439/40000)⟩⟩,
    ⟨.polynomial 104,[15, 13, 189],⟨areaIndex (0,4,8),true,(464793/1000000)⟩⟩, ⟨.polynomial 105,[28, 46, 181],⟨areaIndex (0,1,8),true,(398937/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(398937/1000000)⟩, ⟨areaIndex (0,4,8),true,(464793/1000000)⟩, ⟨areaIndex (0,4,1),true,(15439/40000)⟩,
    ⟨areaIndex (0,3,8),true,(30901/100000)⟩, ⟨areaIndex (0,3,7),true,(288199/1000000)⟩, ⟨areaIndex (0,3,1),true,(16407/50000)⟩,
    ⟨areaIndex (0,3,5),true,(328647/1000000)⟩, ⟨areaIndex (0,3,4),true,(84661/200000)⟩, ⟨areaIndex (0,2,4),true,(45547/125000)⟩,
    ⟨areaIndex (4,5,9),true,(47043/250000)⟩, ⟨areaIndex (4,7,9),true,(21093/125000)⟩, ⟨areaIndex (4,6,9),true,(133183/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 57,[223, 41, 200],⟨areaIndex (2,3,1),true,(31547/100000)⟩⟩, ⟨.polynomial 106,[164, 80, 152],⟨areaIndex (2,4,5),false,(843431/1000000)⟩⟩,
    ⟨.polynomial 59,[36, 16, 193],⟨areaIndex (2,4,8),true,(420487/1000000)⟩⟩, ⟨.polynomial 60,[217, 31, 192],⟨areaIndex (2,5,1),true,(339973/1000000)⟩⟩,
    ⟨.polynomial 61,[32, 161, 185],⟨areaIndex (2,7,9),false,(9309/15625)⟩⟩, ⟨.polynomial 107,[160, 80, 57],⟨areaIndex (3,4,1),true,(494409/1000000)⟩⟩,
    ⟨.polynomial 63,[39, 205, 195],⟨areaIndex (3,5,1),true,(299567/1000000)⟩⟩, ⟨.polynomial 64,[206, 29, 189],⟨areaIndex (3,1,8),true,(397809/1000000)⟩⟩,
    ⟨.polynomial 65,[0, 146, 20],⟨areaIndex (3,1,9),true,(364661/1000000)⟩⟩, ⟨.polynomial 66,[18, 200, 195],⟨areaIndex (4,5,8),true,(93543/250000)⟩⟩,
    ⟨.polynomial 108,[36, 45, 195],⟨areaIndex (4,1,6),true,(189333/500000)⟩⟩, ⟨.polynomial 67,[24, 202, 23],⟨areaIndex (4,1,8),true,(64173/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(64173/125000)⟩, ⟨areaIndex (4,1,6),true,(189333/500000)⟩, ⟨areaIndex (4,5,8),true,(93543/250000)⟩,
    ⟨areaIndex (3,1,9),true,(364661/1000000)⟩, ⟨areaIndex (3,1,8),true,(397809/1000000)⟩, ⟨areaIndex (3,5,1),true,(299567/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(494409/1000000)⟩, ⟨areaIndex (2,7,9),false,(9309/15625)⟩, ⟨areaIndex (2,5,1),true,(339973/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(420487/1000000)⟩, ⟨areaIndex (2,4,5),false,(843431/1000000)⟩, ⟨areaIndex (2,3,1),true,(31547/100000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 67,[161, 203, 24],⟨areaIndex (4,1,9),false,(263629/500000)⟩⟩, ⟨.polynomial 68,[24, 204, 192],⟨areaIndex (4,6,8),true,(319183/1000000)⟩⟩,
    ⟨.polynomial 69,[24, 205, 192],⟨areaIndex (4,7,8),true,(44343/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[19, 65, 62, 162, 161, 160, 159],⟨areaIndex (0,7,9),true,(196213/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[19, 187, 163, 162, 161, 160],⟨areaIndex (0,8,9),false,(122741/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[54, 14, 164, 163, 162, 161],⟨areaIndex (2,4,9),true,(7027/40000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[185, 16, 178, 165, 164, 163, 162],⟨areaIndex (2,5,9),false,(388577/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[242, 238, 61, 166, 165, 164, 163],⟨areaIndex (2,6,9),true,(48943/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[13, 216, 47, 167, 166, 165, 164],⟨areaIndex (5,1,9),true,(183313/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[13, 170, 168, 167, 166, 165],⟨areaIndex (1,8,9),false,(224857/1000000)⟩⟩,
    ⟨.polynomial 76,[51, 6, 203],⟨areaIndex (0,1,9),true,(392773/1000000)⟩⟩, ⟨.polynomial 77,[5, 37, 214],⟨areaIndex (2,4,8),true,(211549/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(211549/500000)⟩, ⟨areaIndex (0,1,9),true,(392773/1000000)⟩, ⟨areaIndex (1,8,9),false,(224857/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(183313/1000000)⟩, ⟨areaIndex (2,6,9),true,(48943/500000)⟩, ⟨areaIndex (2,5,9),false,(388577/500000)⟩,
    ⟨areaIndex (2,4,9),true,(7027/40000)⟩, ⟨areaIndex (0,8,9),false,(122741/500000)⟩, ⟨areaIndex (0,7,9),true,(196213/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(44343/125000)⟩, ⟨areaIndex (4,6,8),true,(319183/1000000)⟩, ⟨areaIndex (4,1,9),false,(263629/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 79,[31, 255, 28, 56, 199],⟨areaIndex (0,4,7),true,(2019/12500)⟩⟩, ⟨.polynomial 81,[32, 253, 263, 26, 198],⟨areaIndex (0,4,6),true,(188549/1000000)⟩⟩,
    ⟨.polynomial 9,[30, 27, 29, 1, 202],⟨areaIndex (0,7,8),true,(4651/20000)⟩⟩, ⟨.polynomial 109,[33, 255, 265, 47, 200],⟨areaIndex (0,5,6),true,(16177/125000)⟩⟩,
    ⟨.polynomial 10,[33, 256, 266, 28, 201],⟨areaIndex (0,1,6),true,(154363/1000000)⟩⟩, ⟨.polynomial 82,[267, 2, 33, 257, 202],⟨areaIndex (0,6,7),true,(55279/500000)⟩⟩,
    ⟨.polynomial 84,[58, 10, 240, 239, 25],⟨areaIndex (2,1,6),true,(13363/100000)⟩⟩, ⟨.polynomial 85,[38, 231, 269, 25, 205],⟨areaIndex (3,4,6),true,(169281/1000000)⟩⟩,
    ⟨.polynomial 86,[270, 24, 35, 232, 206],⟨areaIndex (3,6,8),true,(130379/1000000)⟩⟩, ⟨.polynomial 87,[271, 24, 100, 233, 207],⟨areaIndex (3,6,9),true,(30777/250000)⟩⟩,
    ⟨.polynomial 18,[256, 237, 255, 70, 170],⟨areaIndex (2,3,4),true,(23109/100000)⟩⟩, ⟨.polynomial 88,[42, 20, 10, 238, 206],⟨areaIndex (3,4,7),true,(67277/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(67277/250000)⟩, ⟨areaIndex (2,3,4),true,(23109/100000)⟩, ⟨areaIndex (3,6,9),true,(30777/250000)⟩,
    ⟨areaIndex (3,6,8),true,(130379/1000000)⟩, ⟨areaIndex (3,4,6),true,(169281/1000000)⟩, ⟨areaIndex (2,1,6),true,(13363/100000)⟩,
    ⟨areaIndex (0,6,7),true,(55279/500000)⟩, ⟨areaIndex (0,1,6),true,(154363/1000000)⟩, ⟨areaIndex (0,5,6),true,(16177/125000)⟩,
    ⟨areaIndex (0,7,8),true,(4651/20000)⟩, ⟨areaIndex (0,4,6),true,(188549/1000000)⟩, ⟨areaIndex (0,4,7),true,(2019/12500)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 110,[38, 26, 37, 232, 185],⟨areaIndex (0,4,5),true,(63967/250000)⟩⟩, ⟨.polynomial 90,[2, 228, 13, 239, 192],⟨areaIndex (2,4,9),true,(183107/1000000)⟩⟩,
    ⟨.polynomial 111,[234, 24, 28, 27, 187],⟨areaIndex (4,5,6),true,(116837/500000)⟩⟩, ⟨.polynomial 91,[45, 228, 270, 32, 209],⟨areaIndex (3,5,7),true,(2897/25000)⟩⟩,
    ⟨.polynomial 94,[39, 221, 250, 239, 100],⟨areaIndex (2,1,7),true,(977/6250)⟩⟩, ⟨.polynomial 29,[37, 29, 252, 237, 204],⟨areaIndex (5,1,8),true,(120703/500000)⟩⟩,
    ⟨.polynomial 31,[262, 224, 1, 30, 200],⟨areaIndex (4,1,7),true,(31233/200000)⟩⟩, ⟨.polynomial 33,[281, 233, 15, 243, 186],⟨areaIndex (3,5,6),true,(7461/62500)⟩⟩,
    ⟨.polynomial 112,[48, 226, 17, 243, 180],⟨areaIndex (0,1,7),true,(55869/500000)⟩⟩, ⟨.polynomial 95,[48, 30, 18, 248, 216],⟨areaIndex (3,7,8),true,(30067/125000)⟩⟩,
    ⟨.polynomial 97,[47, 4, 46, 36, 195],⟨areaIndex (0,5,8),true,(178269/500000)⟩⟩, ⟨.polynomial 113,[48, 59, 47, 238, 196],⟨areaIndex (0,8,9),true,(61139/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(61139/500000)⟩, ⟨areaIndex (0,5,8),true,(178269/500000)⟩, ⟨areaIndex (3,7,8),true,(30067/125000)⟩,
    ⟨areaIndex (0,1,7),true,(55869/500000)⟩, ⟨areaIndex (3,5,6),true,(7461/62500)⟩, ⟨areaIndex (4,1,7),true,(31233/200000)⟩,
    ⟨areaIndex (5,1,8),true,(120703/500000)⟩, ⟨areaIndex (2,1,7),true,(977/6250)⟩, ⟨areaIndex (3,5,7),true,(2897/25000)⟩,
    ⟨areaIndex (4,5,6),true,(116837/500000)⟩, ⟨areaIndex (2,4,9),true,(183107/1000000)⟩, ⟨areaIndex (0,4,5),true,(63967/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 43,[259, 234, 62, 6, 208],⟨areaIndex (1,8,9),true,(113601/1000000)⟩⟩, ⟨.polynomial 114,[252, 0, 41, 240, 198],⟨areaIndex (3,8,9),true,(2927/31250)⟩⟩,
    ⟨.polynomial 45,[117, 241, 2, 252, 188],⟨areaIndex (0,4,9),true,(135123/500000)⟩⟩, ⟨.polynomial 98,[118, 229, 35, 1, 34],⟨areaIndex (3,7,9),true,(47389/250000)⟩⟩,
    ⟨.polynomial 47,[1, 3, 29, 243, 39],⟨areaIndex (0,8,9),true,(25501/200000)⟩⟩, ⟨.polynomial 49,[15, 4, 263, 244, 40],⟨areaIndex (2,8,9),true,(80931/500000)⟩⟩,
    ⟨.polynomial 49,[16, 5, 264, 245, 115],⟨areaIndex (4,1,9),true,(157927/500000)⟩⟩, ⟨.polynomial 50,[265, 241, 1, 34, 36],⟨areaIndex (1,8,9),true,(30307/250000)⟩⟩,
    ⟨.polynomial 53,[258, 234, 4, 247, 194],⟨areaIndex (4,7,9),true,(179663/1000000)⟩⟩, ⟨.polynomial 99,[2, 243, 248, 36, 35],⟨areaIndex (4,5,9),true,(206453/1000000)⟩⟩,
    ⟨.polynomial 115,[66, 235, 221],⟨areaIndex (0,4,1),false,(818189/1000000)⟩⟩, ⟨.polynomial 100,[301, 33, 278],⟨areaIndex (0,2,4),true,(374549/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(374549/1000000)⟩, ⟨areaIndex (0,4,1),false,(818189/1000000)⟩, ⟨areaIndex (4,5,9),true,(206453/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(179663/1000000)⟩, ⟨areaIndex (1,8,9),true,(30307/250000)⟩, ⟨areaIndex (4,1,9),true,(157927/500000)⟩,
    ⟨areaIndex (2,8,9),true,(80931/500000)⟩, ⟨areaIndex (0,8,9),true,(25501/200000)⟩, ⟨areaIndex (3,7,9),true,(47389/250000)⟩,
    ⟨areaIndex (0,4,9),true,(135123/500000)⟩, ⟨areaIndex (3,8,9),true,(2927/31250)⟩, ⟨areaIndex (1,8,9),true,(113601/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 101,[298, 34, 28],⟨areaIndex (0,3,4),true,(45083/100000)⟩⟩, ⟨.polynomial 54,[299, 33, 17],⟨areaIndex (0,3,5),true,(10681/31250)⟩⟩,
    ⟨.polynomial 55,[300, 33, 262],⟨areaIndex (0,3,1),true,(340363/1000000)⟩⟩, ⟨.polynomial 102,[301, 33, 261],⟨areaIndex (0,3,7),true,(148279/500000)⟩⟩,
    ⟨.polynomial 56,[302, 292, 31],⟨areaIndex (0,3,8),true,(316379/1000000)⟩⟩, ⟨.polynomial 116,[303, 292, 31],⟨areaIndex (0,3,9),true,(77277/250000)⟩⟩,
    ⟨.polynomial 103,[41, 21, 23],⟨areaIndex (0,4,1),true,(429423/1000000)⟩⟩, ⟨.polynomial 103,[8, 22, 24],⟨areaIndex (0,4,7),false,(275143/500000)⟩⟩,
    ⟨.polynomial 104,[17, 15, 259],⟨areaIndex (0,4,8),true,(490751/1000000)⟩⟩, ⟨.polynomial 105,[24, 42, 251],⟨areaIndex (0,1,8),true,(54661/125000)⟩⟩,
    ⟨.polynomial 57,[293, 39, 270],⟨areaIndex (2,3,1),true,(31963/100000)⟩⟩, ⟨.polynomial 106,[234, 67, 222],⟨areaIndex (2,4,5),false,(167109/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(167109/200000)⟩, ⟨areaIndex (2,3,1),true,(31963/100000)⟩, ⟨areaIndex (0,1,8),true,(54661/125000)⟩,
    ⟨areaIndex (0,4,8),true,(490751/1000000)⟩, ⟨areaIndex (0,4,7),false,(275143/500000)⟩, ⟨areaIndex (0,4,1),true,(429423/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(77277/250000)⟩, ⟨areaIndex (0,3,8),true,(316379/1000000)⟩, ⟨areaIndex (0,3,7),true,(148279/500000)⟩,
    ⟨areaIndex (0,3,1),true,(340363/1000000)⟩, ⟨areaIndex (0,3,5),true,(10681/31250)⟩, ⟨areaIndex (0,3,4),true,(45083/100000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 58,[291, 287, 33],⟨areaIndex (2,4,5),true,(209837/500000)⟩⟩, ⟨.polynomial 59,[35, 19, 264],⟨areaIndex (2,4,8),true,(437969/1000000)⟩⟩,
    ⟨.polynomial 60,[288, 33, 263],⟨areaIndex (2,5,1),true,(4279/12500)⟩⟩, ⟨.polynomial 107,[230, 67, 63],⟨areaIndex (3,4,1),true,(144733/250000)⟩⟩,
    ⟨.polynomial 117,[278, 26, 267],⟨areaIndex (3,4,8),true,(17479/62500)⟩⟩, ⟨.polynomial 63,[37, 276, 266],⟨areaIndex (3,5,1),true,(7547/25000)⟩⟩,
    ⟨.polynomial 64,[277, 32, 260],⟨areaIndex (3,1,8),true,(53317/125000)⟩⟩, ⟨.polynomial 65,[0, 217, 23],⟨areaIndex (3,1,9),true,(401503/1000000)⟩⟩,
    ⟨.polynomial 66,[22, 271, 266],⟨areaIndex (4,5,8),true,(392453/1000000)⟩⟩, ⟨.polynomial 67,[26, 272, 25],⟨areaIndex (4,1,8),true,(265041/500000)⟩⟩,
    ⟨.polynomial 67,[231, 273, 26],⟨areaIndex (4,1,9),false,(519143/1000000)⟩⟩, ⟨.polynomial 69,[26, 274, 261],⟨areaIndex (4,7,8),true,(365663/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(365663/1000000)⟩, ⟨areaIndex (4,1,9),false,(519143/1000000)⟩, ⟨areaIndex (4,1,8),true,(265041/500000)⟩,
    ⟨areaIndex (4,5,8),true,(392453/1000000)⟩, ⟨areaIndex (3,1,9),true,(401503/1000000)⟩, ⟨areaIndex (3,1,8),true,(53317/125000)⟩,
    ⟨areaIndex (3,5,1),true,(7547/25000)⟩, ⟨areaIndex (3,4,8),true,(17479/62500)⟩, ⟨areaIndex (3,4,1),true,(144733/250000)⟩,
    ⟨areaIndex (2,5,1),true,(4279/12500)⟩, ⟨areaIndex (2,4,8),true,(437969/1000000)⟩, ⟨areaIndex (2,4,5),true,(209837/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[22, 47, 37, 231, 230, 229, 228],⟨areaIndex (0,5,9),true,(306757/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[21, 60, 58, 232, 231, 230, 229],⟨areaIndex (0,7,9),true,(5443/25000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[21, 257, 233, 232, 231, 230],⟨areaIndex (0,8,9),false,(15217/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[254, 15, 247, 234, 233, 232, 231],⟨areaIndex (2,5,9),false,(193751/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[10, 284, 46, 235, 234, 233, 232],⟨areaIndex (5,1,9),true,(190441/1000000)⟩⟩, ⟨.polynomial 76,[44, 3, 270],⟨areaIndex (0,1,9),true,(211229/500000)⟩⟩,
    ⟨.polynomial 79,[29, 321, 26, 53, 265],⟨areaIndex (0,4,7),true,(47811/250000)⟩⟩, ⟨.polynomial 81,[30, 319, 329, 22, 264],⟨areaIndex (0,4,6),true,(6247/31250)⟩⟩,
    ⟨.polynomial 9,[28, 23, 27, 1, 268],⟨areaIndex (0,7,8),true,(1303/5000)⟩⟩, ⟨.polynomial 109,[31, 321, 331, 46, 266],⟨areaIndex (0,5,6),true,(7413/50000)⟩⟩,
    ⟨.polynomial 10,[31, 322, 332, 24, 267],⟨areaIndex (0,1,6),true,(1651/10000)⟩⟩, ⟨.polynomial 82,[333, 2, 31, 323, 268],⟨areaIndex (0,6,7),true,(7393/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(7393/62500)⟩, ⟨areaIndex (0,1,6),true,(1651/10000)⟩, ⟨areaIndex (0,5,6),true,(7413/50000)⟩,
    ⟨areaIndex (0,7,8),true,(1303/5000)⟩, ⟨areaIndex (0,4,6),true,(6247/31250)⟩, ⟨areaIndex (0,4,7),true,(47811/250000)⟩,
    ⟨areaIndex (0,1,9),true,(211229/500000)⟩, ⟨areaIndex (5,1,9),true,(190441/1000000)⟩, ⟨areaIndex (2,5,9),false,(193751/250000)⟩,
    ⟨areaIndex (0,8,9),false,(15217/62500)⟩, ⟨areaIndex (0,7,9),true,(5443/25000)⟩, ⟨areaIndex (0,5,9),true,(306757/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 118,[36, 21, 339, 23, 259],⟨areaIndex (0,2,5),true,(168873/1000000)⟩⟩, ⟨.polynomial 14,[316, 308, 23, 66, 260],⟨areaIndex (2,6,8),true,(62133/500000)⟩⟩,
    ⟨.polynomial 85,[37, 298, 336, 22, 272],⟨areaIndex (3,4,6),true,(189949/1000000)⟩⟩, ⟨.polynomial 86,[337, 20, 34, 299, 273],⟨areaIndex (3,6,8),true,(137037/1000000)⟩⟩,
    ⟨.polynomial 18,[322, 23, 321, 64, 236],⟨areaIndex (2,3,4),true,(29721/125000)⟩⟩, ⟨.polynomial 88,[40, 17, 10, 24, 272],⟨areaIndex (3,4,7),true,(300959/1000000)⟩⟩,
    ⟨.polynomial 110,[35, 21, 33, 298, 251],⟨areaIndex (0,4,5),true,(4563/15625)⟩⟩, ⟨.polynomial 90,[2, 294, 29, 305, 258],⟨areaIndex (2,4,9),true,(189139/1000000)⟩⟩,
    ⟨.polynomial 119,[300, 20, 23, 61, 253],⟨areaIndex (4,5,7),true,(129939/1000000)⟩⟩, ⟨.polynomial 120,[8, 294, 336, 30, 275],⟨areaIndex (2,5,7),true,(47147/500000)⟩⟩,
    ⟨.polynomial 94,[35, 287, 316, 305, 166],⟨areaIndex (2,1,7),true,(39241/250000)⟩⟩, ⟨.polynomial 29,[32, 25, 318, 303, 270],⟨areaIndex (5,1,8),true,(49679/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(49679/200000)⟩, ⟨areaIndex (2,1,7),true,(39241/250000)⟩, ⟨areaIndex (2,5,7),true,(47147/500000)⟩,
    ⟨areaIndex (4,5,7),true,(129939/1000000)⟩, ⟨areaIndex (2,4,9),true,(189139/1000000)⟩, ⟨areaIndex (0,4,5),true,(4563/15625)⟩,
    ⟨areaIndex (3,4,7),true,(300959/1000000)⟩, ⟨areaIndex (2,3,4),true,(29721/125000)⟩, ⟨areaIndex (3,6,8),true,(137037/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(189949/1000000)⟩, ⟨areaIndex (2,6,8),true,(62133/500000)⟩, ⟨areaIndex (0,2,5),true,(168873/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 121,[32, 290, 307, 26, 260],⟨areaIndex (4,1,7),true,(41627/250000)⟩⟩, ⟨.polynomial 33,[347, 299, 15, 309, 252],⟨areaIndex (3,5,6),true,(31221/250000)⟩⟩,
    ⟨.polynomial 37,[46, 5, 341, 8, 42],⟨areaIndex (3,5,7),true,(120889/1000000)⟩⟩, ⟨.polynomial 112,[47, 293, 18, 310, 247],⟨areaIndex (0,1,7),true,(119551/1000000)⟩⟩,
    ⟨.polynomial 95,[47, 28, 19, 35, 283],⟨areaIndex (3,7,8),true,(259927/1000000)⟩⟩, ⟨.polynomial 97,[44, 5, 43, 32, 262],⟨areaIndex (0,5,8),true,(400227/1000000)⟩⟩,
    ⟨.polynomial 113,[45, 58, 44, 305, 263],⟨areaIndex (0,8,9),true,(5463/40000)⟩⟩, ⟨.polynomial 114,[38, 59, 36, 306, 264],⟨areaIndex (3,8,9),true,(50159/500000)⟩⟩,
    ⟨.polynomial 45,[50, 307, 1, 318, 254],⟨areaIndex (0,4,9),true,(283387/1000000)⟩⟩, ⟨.polynomial 122,[0, 303, 32, 308, 30],⟨areaIndex (4,5,9),true,(225419/1000000)⟩⟩,
    ⟨.polynomial 47,[1, 62, 28, 309, 35],⟨areaIndex (0,8,9),true,(28371/200000)⟩⟩, ⟨.polynomial 123,[2, 297, 33, 310, 32],⟨areaIndex (4,7,9),true,(191409/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(191409/1000000)⟩, ⟨areaIndex (0,8,9),true,(28371/200000)⟩, ⟨areaIndex (4,5,9),true,(225419/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(283387/1000000)⟩, ⟨areaIndex (3,8,9),true,(50159/500000)⟩, ⟨areaIndex (0,8,9),true,(5463/40000)⟩,
    ⟨areaIndex (0,5,8),true,(400227/1000000)⟩, ⟨areaIndex (3,7,8),true,(259927/1000000)⟩, ⟨areaIndex (0,1,7),true,(119551/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(120889/1000000)⟩, ⟨areaIndex (3,5,6),true,(31221/250000)⟩, ⟨areaIndex (4,1,7),true,(41627/250000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 49,[16, 64, 330, 311, 37],⟨areaIndex (2,8,9),true,(168491/1000000)⟩⟩, ⟨.polynomial 50,[331, 307, 0, 32, 33],⟨areaIndex (1,8,9),true,(62341/500000)⟩⟩,
    ⟨.polynomial 124,[324, 0, 42, 313, 260],⟨areaIndex (4,1,9),true,(167287/500000)⟩⟩, ⟨.polynomial 115,[63, 300, 286],⟨areaIndex (0,4,1),false,(50501/62500)⟩⟩,
    ⟨.polynomial 100,[366, 32, 343],⟨areaIndex (0,2,4),true,(24119/62500)⟩⟩, ⟨.polynomial 101,[363, 33, 26],⟨areaIndex (0,3,4),true,(482853/1000000)⟩⟩,
    ⟨.polynomial 54,[364, 32, 16],⟨areaIndex (0,3,5),true,(5721/15625)⟩⟩, ⟨.polynomial 55,[365, 32, 327],⟨areaIndex (0,3,1),true,(3511/10000)⟩⟩,
    ⟨.polynomial 102,[366, 32, 326],⟨areaIndex (0,3,7),true,(9509/31250)⟩⟩, ⟨.polynomial 56,[367, 357, 29],⟨areaIndex (0,3,8),true,(323037/1000000)⟩⟩,
    ⟨.polynomial 125,[0, 11, 268],⟨areaIndex (0,3,9),true,(318631/1000000)⟩⟩, ⟨.polynomial 103,[40, 19, 22],⟨areaIndex (0,4,1),true,(477303/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(477303/1000000)⟩, ⟨areaIndex (0,3,9),true,(318631/1000000)⟩, ⟨areaIndex (0,3,8),true,(323037/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(9509/31250)⟩, ⟨areaIndex (0,3,1),true,(3511/10000)⟩, ⟨areaIndex (0,3,5),true,(5721/15625)⟩,
    ⟨areaIndex (0,3,4),true,(482853/1000000)⟩, ⟨areaIndex (0,2,4),true,(24119/62500)⟩, ⟨areaIndex (0,4,1),false,(50501/62500)⟩,
    ⟨areaIndex (4,1,9),true,(167287/500000)⟩, ⟨areaIndex (1,8,9),true,(62341/500000)⟩, ⟨areaIndex (2,8,9),true,(168491/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 103,[8, 20, 23],⟨areaIndex (0,4,7),false,(521957/1000000)⟩⟩, ⟨.polynomial 104,[16, 14, 324],⟨areaIndex (0,4,8),true,(259121/500000)⟩⟩,
    ⟨.polynomial 126,[365, 22, 323],⟨areaIndex (0,5,1),true,(305551/1000000)⟩⟩, ⟨.polynomial 105,[23, 42, 317],⟨areaIndex (0,1,8),true,(473151/1000000)⟩⟩,
    ⟨.polynomial 106,[299, 61, 287],⟨areaIndex (2,4,5),false,(416599/500000)⟩⟩, ⟨.polynomial 59,[33, 16, 328],⟨areaIndex (2,4,8),true,(45063/100000)⟩⟩,
    ⟨.polynomial 60,[32, 31, 327],⟨areaIndex (2,5,1),true,(172129/500000)⟩⟩, ⟨.polynomial 61,[32, 296, 320],⟨areaIndex (2,7,9),false,(118557/200000)⟩⟩,
    ⟨.polynomial 107,[295, 61, 58],⟨areaIndex (3,4,1),true,(624357/1000000)⟩⟩, ⟨.polynomial 117,[343, 25, 332],⟨areaIndex (3,4,8),true,(143159/500000)⟩⟩,
    ⟨.polynomial 63,[31, 341, 331],⟨areaIndex (3,5,1),true,(306889/1000000)⟩⟩, ⟨.polynomial 64,[342, 30, 325],⟨areaIndex (3,1,8),true,(445927/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(445927/1000000)⟩, ⟨areaIndex (3,5,1),true,(306889/1000000)⟩, ⟨areaIndex (3,4,8),true,(143159/500000)⟩,
    ⟨areaIndex (3,4,1),true,(624357/1000000)⟩, ⟨areaIndex (2,7,9),false,(118557/200000)⟩, ⟨areaIndex (2,5,1),true,(172129/500000)⟩,
    ⟨areaIndex (2,4,8),true,(45063/100000)⟩, ⟨areaIndex (2,4,5),false,(416599/500000)⟩, ⟨areaIndex (0,1,8),true,(473151/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(305551/1000000)⟩, ⟨areaIndex (0,4,8),true,(259121/500000)⟩, ⟨areaIndex (0,4,7),false,(521957/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 65,[0, 282, 22],⟨areaIndex (3,1,9),true,(106087/250000)⟩⟩, ⟨.polynomial 66,[27, 336, 331],⟨areaIndex (4,5,8),true,(411419/1000000)⟩⟩,
    ⟨.polynomial 67,[23, 337, 24],⟨areaIndex (4,1,8),true,(8629/15625)⟩⟩, ⟨.polynomial 67,[296, 338, 25],⟨areaIndex (4,1,9),false,(515689/1000000)⟩⟩,
    ⟨.polynomial 69,[28, 339, 326],⟨areaIndex (4,7,8),true,(377409/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[22, 46, 35, 296, 295, 294, 293],⟨areaIndex (0,5,9),true,(42719/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[21, 59, 57, 297, 296, 295, 294],⟨areaIndex (0,7,9),true,(240989/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[21, 322, 298, 297, 296, 295],⟨areaIndex (0,8,9),false,(241657/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[319, 15, 312, 299, 298, 297, 296],⟨areaIndex (2,5,9),false,(193591/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[376, 372, 55, 300, 299, 298, 297],⟨areaIndex (2,6,9),true,(101527/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[11, 350, 46, 301, 300, 299, 298],⟨areaIndex (5,1,9),true,(193713/1000000)⟩⟩, ⟨.polynomial 76,[43, 4, 336],⟨areaIndex (0,1,9),true,(22677/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(22677/50000)⟩, ⟨areaIndex (5,1,9),true,(193713/1000000)⟩, ⟨areaIndex (2,6,9),true,(101527/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(193591/250000)⟩, ⟨areaIndex (0,8,9),false,(241657/1000000)⟩, ⟨areaIndex (0,7,9),true,(240989/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(42719/125000)⟩, ⟨areaIndex (4,7,8),true,(377409/1000000)⟩, ⟨areaIndex (4,1,9),false,(515689/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(8629/15625)⟩, ⟨areaIndex (4,5,8),true,(411419/1000000)⟩, ⟨areaIndex (3,1,9),true,(106087/250000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 79,[30, 387, 27, 53, 331],⟨areaIndex (0,4,7),true,(108577/500000)⟩⟩, ⟨.polynomial 81,[31, 385, 395, 23, 330],⟨areaIndex (0,4,6),true,(212539/1000000)⟩⟩,
    ⟨.polynomial 9,[29, 24, 28, 1, 334],⟨areaIndex (0,7,8),true,(11527/40000)⟩⟩, ⟨.polynomial 109,[32, 387, 397, 45, 332],⟨areaIndex (0,5,6),true,(32541/200000)⟩⟩,
    ⟨.polynomial 10,[32, 388, 398, 24, 333],⟨areaIndex (0,1,6),true,(87497/500000)⟩⟩, ⟨.polynomial 82,[399, 2, 32, 389, 334],⟨areaIndex (0,6,7),true,(125783/1000000)⟩⟩,
    ⟨.polynomial 84,[55, 8, 372, 371, 22],⟨areaIndex (2,1,6),true,(67881/500000)⟩⟩, ⟨.polynomial 85,[37, 363, 401, 22, 337],⟨areaIndex (3,4,6),true,(40847/200000)⟩⟩,
    ⟨.polynomial 127,[36, 22, 34, 23, 316],⟨areaIndex (0,3,4),true,(15247/31250)⟩⟩, ⟨.polynomial 86,[403, 21, 35, 365, 339],⟨areaIndex (3,6,8),true,(70921/500000)⟩⟩,
    ⟨.polynomial 18,[388, 24, 387, 64, 302],⟨areaIndex (2,3,4),true,(49777/200000)⟩⟩, ⟨.polynomial 88,[2, 18, 10, 25, 338],⟨areaIndex (3,4,7),true,(13581/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(13581/40000)⟩, ⟨areaIndex (2,3,4),true,(49777/200000)⟩, ⟨areaIndex (3,6,8),true,(70921/500000)⟩,
    ⟨areaIndex (0,3,4),true,(15247/31250)⟩, ⟨areaIndex (3,4,6),true,(40847/200000)⟩, ⟨areaIndex (2,1,6),true,(67881/500000)⟩,
    ⟨areaIndex (0,6,7),true,(125783/1000000)⟩, ⟨areaIndex (0,1,6),true,(87497/500000)⟩, ⟨areaIndex (0,5,6),true,(32541/200000)⟩,
    ⟨areaIndex (0,7,8),true,(11527/40000)⟩, ⟨areaIndex (0,4,6),true,(212539/1000000)⟩, ⟨areaIndex (0,4,7),true,(108577/500000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 110,[36, 22, 34, 364, 317],⟨areaIndex (0,4,5),true,(83371/250000)⟩⟩, ⟨.polynomial 90,[2, 360, 31, 371, 324],⟨areaIndex (2,4,9),true,(97897/500000)⟩⟩,
    ⟨.polynomial 119,[366, 21, 24, 61, 319],⟨areaIndex (4,5,7),true,(14127/100000)⟩⟩, ⟨.polynomial 128,[36, 24, 35, 367, 47],⟨areaIndex (5,1,8),true,(263293/1000000)⟩⟩,
    ⟨.polynomial 121,[31, 354, 371, 25, 324],⟨areaIndex (4,1,7),true,(176657/1000000)⟩⟩, ⟨.polynomial 33,[411, 363, 13, 373, 316],⟨areaIndex (3,5,6),true,(64553/500000)⟩⟩,
    ⟨.polynomial 37,[45, 3, 405, 6, 41],⟨areaIndex (3,5,7),true,(142851/1000000)⟩⟩, ⟨.polynomial 112,[46, 357, 16, 374, 311],⟨areaIndex (0,1,7),true,(63563/500000)⟩⟩,
    ⟨.polynomial 95,[46, 27, 17, 34, 347],⟨areaIndex (3,7,8),true,(140893/500000)⟩⟩, ⟨.polynomial 97,[43, 5, 41, 31, 326],⟨areaIndex (0,5,8),true,(225747/500000)⟩⟩,
    ⟨.polynomial 113,[44, 56, 42, 369, 327],⟨areaIndex (0,8,9),true,(37027/250000)⟩⟩, ⟨.polynomial 114,[37, 57, 35, 370, 328],⟨areaIndex (3,8,9),true,(52613/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(52613/500000)⟩, ⟨areaIndex (0,8,9),true,(37027/250000)⟩, ⟨areaIndex (0,5,8),true,(225747/500000)⟩,
    ⟨areaIndex (3,7,8),true,(140893/500000)⟩, ⟨areaIndex (0,1,7),true,(63563/500000)⟩, ⟨areaIndex (3,5,7),true,(142851/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(64553/500000)⟩, ⟨areaIndex (4,1,7),true,(176657/1000000)⟩, ⟨areaIndex (5,1,8),true,(263293/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(14127/100000)⟩, ⟨areaIndex (2,4,9),true,(97897/500000)⟩, ⟨areaIndex (0,4,5),true,(83371/250000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 45,[49, 371, 1, 382, 318],⟨areaIndex (0,4,9),true,(11871/40000)⟩⟩, ⟨.polynomial 122,[0, 367, 31, 372, 29],⟨areaIndex (4,5,9),true,(61433/250000)⟩⟩,
    ⟨.polynomial 47,[1, 60, 26, 373, 34],⟨areaIndex (0,8,9),true,(30709/200000)⟩⟩, ⟨.polynomial 123,[2, 361, 32, 374, 31],⟨areaIndex (4,7,9),true,(103477/500000)⟩⟩,
    ⟨.polynomial 49,[14, 62, 394, 375, 36],⟨areaIndex (2,8,9),true,(34499/200000)⟩⟩, ⟨.polynomial 50,[395, 371, 0, 30, 32],⟨areaIndex (1,8,9),true,(126499/1000000)⟩⟩,
    ⟨.polynomial 124,[388, 0, 41, 377, 324],⟨areaIndex (4,1,9),true,(70051/200000)⟩⟩, ⟨.polynomial 115,[62, 364, 350],⟨areaIndex (0,4,1),false,(796661/1000000)⟩⟩,
    ⟨.polynomial 100,[430, 30, 407],⟨areaIndex (0,2,4),true,(398539/1000000)⟩⟩, ⟨.polynomial 101,[427, 31, 25],⟨areaIndex (0,3,4),true,(254887/500000)⟩⟩,
    ⟨.polynomial 54,[428, 30, 16],⟨areaIndex (0,3,5),true,(384811/1000000)⟩⟩, ⟨.polynomial 55,[429, 30, 391],⟨areaIndex (0,3,1),true,(180497/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(180497/500000)⟩, ⟨areaIndex (0,3,5),true,(384811/1000000)⟩, ⟨areaIndex (0,3,4),true,(254887/500000)⟩,
    ⟨areaIndex (0,2,4),true,(398539/1000000)⟩, ⟨areaIndex (0,4,1),false,(796661/1000000)⟩, ⟨areaIndex (4,1,9),true,(70051/200000)⟩,
    ⟨areaIndex (1,8,9),true,(126499/1000000)⟩, ⟨areaIndex (2,8,9),true,(34499/200000)⟩, ⟨areaIndex (4,7,9),true,(103477/500000)⟩,
    ⟨areaIndex (0,8,9),true,(30709/200000)⟩, ⟨areaIndex (4,5,9),true,(61433/250000)⟩, ⟨areaIndex (0,4,9),true,(11871/40000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 102,[430, 30, 390],⟨areaIndex (0,3,7),true,(311783/1000000)⟩⟩, ⟨.polynomial 56,[431, 421, 27],⟨areaIndex (0,3,8),true,(163921/500000)⟩⟩,
    ⟨.polynomial 125,[0, 11, 332],⟨areaIndex (0,3,9),true,(167563/500000)⟩⟩, ⟨.polynomial 103,[38, 19, 22],⟨areaIndex (0,4,1),true,(520937/1000000)⟩⟩,
    ⟨.polynomial 103,[8, 20, 23],⟨areaIndex (0,4,7),false,(246439/500000)⟩⟩, ⟨.polynomial 104,[16, 14, 388],⟨areaIndex (0,4,8),true,(13583/25000)⟩⟩,
    ⟨.polynomial 126,[429, 22, 387],⟨areaIndex (0,5,1),true,(156563/500000)⟩⟩, ⟨.polynomial 105,[23, 40, 381],⟨areaIndex (0,1,8),true,(508301/1000000)⟩⟩,
    ⟨.polynomial 57,[423, 37, 400],⟨areaIndex (2,3,1),true,(160881/500000)⟩⟩, ⟨.polynomial 106,[364, 62, 352],⟨areaIndex (2,4,5),false,(41563/50000)⟩⟩,
    ⟨.polynomial 59,[32, 17, 393],⟨areaIndex (2,4,8),true,(461289/1000000)⟩⟩, ⟨.polynomial 107,[358, 59, 56],⟨areaIndex (3,4,1),true,(332961/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(332961/500000)⟩, ⟨areaIndex (2,4,8),true,(461289/1000000)⟩, ⟨areaIndex (2,4,5),false,(41563/50000)⟩,
    ⟨areaIndex (2,3,1),true,(160881/500000)⟩, ⟨areaIndex (0,1,8),true,(508301/1000000)⟩, ⟨areaIndex (0,5,1),true,(156563/500000)⟩,
    ⟨areaIndex (0,4,8),true,(13583/25000)⟩, ⟨areaIndex (0,4,7),false,(246439/500000)⟩, ⟨areaIndex (0,4,1),true,(520937/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(167563/500000)⟩, ⟨areaIndex (0,3,8),true,(163921/500000)⟩, ⟨areaIndex (0,3,7),true,(311783/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 117,[406, 24, 395],⟨areaIndex (3,4,8),true,(145613/500000)⟩⟩, ⟨.polynomial 63,[30, 404, 394],⟨areaIndex (3,5,1),true,(328851/1000000)⟩⟩,
    ⟨.polynomial 64,[405, 29, 388],⟨areaIndex (3,1,8),true,(233893/500000)⟩⟩, ⟨.polynomial 65,[0, 345, 21],⟨areaIndex (3,1,9),true,(56003/125000)⟩⟩,
    ⟨.polynomial 66,[26, 399, 394],⟨areaIndex (4,5,8),true,(107933/250000)⟩⟩, ⟨.polynomial 67,[22, 400, 23],⟨areaIndex (4,1,8),true,(284877/500000)⟩⟩,
    ⟨.polynomial 67,[359, 401, 24],⟨areaIndex (4,1,9),false,(32117/62500)⟩⟩, ⟨.polynomial 69,[27, 402, 389],⟨areaIndex (4,7,8),true,(196477/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[21, 43, 34, 359, 358, 357, 356],⟨areaIndex (0,5,9),true,(189833/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[20, 56, 54, 360, 359, 358, 357],⟨areaIndex (0,7,9),true,(262331/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[20, 385, 361, 360, 359, 358],⟨areaIndex (0,8,9),false,(120173/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[382, 13, 375, 362, 361, 360, 359],⟨areaIndex (2,5,9),false,(154767/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(154767/200000)⟩, ⟨areaIndex (0,8,9),false,(120173/500000)⟩, ⟨areaIndex (0,7,9),true,(262331/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(189833/500000)⟩, ⟨areaIndex (4,7,8),true,(196477/500000)⟩, ⟨areaIndex (4,1,9),false,(32117/62500)⟩,
    ⟨areaIndex (4,1,8),true,(284877/500000)⟩, ⟨areaIndex (4,5,8),true,(107933/250000)⟩, ⟨areaIndex (3,1,9),true,(56003/125000)⟩,
    ⟨areaIndex (3,1,8),true,(233893/500000)⟩, ⟨areaIndex (3,5,1),true,(328851/1000000)⟩, ⟨areaIndex (3,4,8),true,(145613/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[10, 412, 44, 363, 362, 361, 360],⟨areaIndex (5,1,9),true,(101883/500000)⟩⟩, ⟨.polynomial 76,[41, 3, 398],⟨areaIndex (0,1,9),true,(482457/1000000)⟩⟩,
    ⟨.polynomial 79,[28, 449, 25, 49, 393],⟨areaIndex (0,4,7),true,(30719/125000)⟩⟩, ⟨.polynomial 81,[29, 447, 457, 21, 392],⟨areaIndex (0,4,6),true,(223579/1000000)⟩⟩,
    ⟨.polynomial 9,[27, 22, 26, 1, 396],⟨areaIndex (0,7,8),true,(63231/200000)⟩⟩, ⟨.polynomial 109,[30, 449, 459, 43, 394],⟨areaIndex (0,5,6),true,(177553/1000000)⟩⟩,
    ⟨.polynomial 10,[30, 450, 460, 22, 395],⟨areaIndex (0,1,6),true,(184557/1000000)⟩⟩, ⟨.polynomial 82,[461, 2, 30, 451, 396],⟨areaIndex (0,6,7),true,(26663/200000)⟩⟩,
    ⟨.polynomial 127,[32, 19, 30, 20, 376],⟨areaIndex (0,3,4),true,(26109/50000)⟩⟩, ⟨.polynomial 86,[463, 18, 31, 425, 399],⟨areaIndex (3,6,8),true,(146761/1000000)⟩⟩,
    ⟨.polynomial 18,[448, 21, 447, 58, 362],⟨areaIndex (2,3,4),true,(1627/6250)⟩⟩, ⟨.polynomial 88,[2, 15, 8, 22, 398],⟨areaIndex (3,4,7),true,(76299/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(76299/200000)⟩, ⟨areaIndex (2,3,4),true,(1627/6250)⟩, ⟨areaIndex (3,6,8),true,(146761/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(26109/50000)⟩, ⟨areaIndex (0,6,7),true,(26663/200000)⟩, ⟨areaIndex (0,1,6),true,(184557/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(177553/1000000)⟩, ⟨areaIndex (0,7,8),true,(63231/200000)⟩, ⟨areaIndex (0,4,6),true,(223579/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(30719/125000)⟩, ⟨areaIndex (0,1,9),true,(482457/1000000)⟩, ⟨areaIndex (5,1,9),true,(101883/500000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 110,[32, 19, 30, 424, 377],⟨areaIndex (0,4,5),true,(93893/250000)⟩⟩, ⟨.polynomial 90,[2, 420, 26, 431, 384],⟨areaIndex (2,4,9),true,(201979/1000000)⟩⟩,
    ⟨.polynomial 119,[426, 18, 21, 57, 379],⟨areaIndex (4,5,7),true,(38457/250000)⟩⟩, ⟨.polynomial 128,[32, 21, 31, 427, 43],⟨areaIndex (5,1,8),true,(141639/500000)⟩⟩,
    ⟨.polynomial 94,[31, 413, 442, 431, 292],⟨areaIndex (2,1,7),true,(78647/500000)⟩⟩, ⟨.polynomial 121,[29, 415, 432, 23, 385],⟨areaIndex (4,1,7),true,(7421/40000)⟩⟩,
    ⟨.polynomial 33,[472, 424, 12, 434, 377],⟨areaIndex (3,5,6),true,(66723/500000)⟩⟩, ⟨.polynomial 37,[42, 4, 466, 7, 38],⟨areaIndex (3,5,7),true,(169291/1000000)⟩⟩,
    ⟨.polynomial 112,[43, 418, 15, 435, 372],⟨areaIndex (0,1,7),true,(67369/500000)⟩⟩, ⟨.polynomial 95,[43, 25, 16, 32, 408],⟨areaIndex (3,7,8),true,(304493/1000000)⟩⟩,
    ⟨.polynomial 97,[40, 6, 38, 29, 387],⟨areaIndex (0,5,8),true,(509101/1000000)⟩⟩, ⟨.polynomial 113,[41, 53, 39, 430, 388],⟨areaIndex (0,8,9),true,(6327/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(6327/40000)⟩, ⟨areaIndex (0,5,8),true,(509101/1000000)⟩, ⟨areaIndex (3,7,8),true,(304493/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(67369/500000)⟩, ⟨areaIndex (3,5,7),true,(169291/1000000)⟩, ⟨areaIndex (3,5,6),true,(66723/500000)⟩,
    ⟨areaIndex (4,1,7),true,(7421/40000)⟩, ⟨areaIndex (2,1,7),true,(78647/500000)⟩, ⟨areaIndex (5,1,8),true,(141639/500000)⟩,
    ⟨areaIndex (4,5,7),true,(38457/250000)⟩, ⟨areaIndex (2,4,9),true,(201979/1000000)⟩, ⟨areaIndex (0,4,5),true,(93893/250000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 43,[451, 426, 55, 8, 400],⟨areaIndex (1,8,9),true,(63263/500000)⟩⟩, ⟨.polynomial 114,[36, 0, 34, 432, 390],⟨areaIndex (3,8,9),true,(27391/250000)⟩⟩,
    ⟨.polynomial 129,[35, 428, 0, 10, 395],⟨areaIndex (1,8,9),true,(25331/200000)⟩⟩, ⟨.polynomial 45,[48, 434, 3, 445, 381],⟨areaIndex (0,4,9),true,(62733/200000)⟩⟩,
    ⟨.polynomial 122,[0, 430, 31, 435, 29],⟨areaIndex (4,5,9),true,(134139/500000)⟩⟩, ⟨.polynomial 47,[1, 2, 27, 436, 34],⟨areaIndex (0,8,9),true,(10289/62500)⟩⟩,
    ⟨.polynomial 123,[2, 424, 32, 437, 31],⟨areaIndex (4,7,9),true,(222877/1000000)⟩⟩, ⟨.polynomial 49,[17, 4, 457, 438, 36],⟨areaIndex (2,8,9),true,(175381/1000000)⟩⟩,
    ⟨.polynomial 50,[458, 434, 0, 31, 32],⟨areaIndex (1,8,9),true,(64793/500000)⟩⟩, ⟨.polynomial 124,[451, 0, 41, 440, 387],⟨areaIndex (4,1,9),true,(367273/1000000)⟩⟩,
    ⟨.polynomial 115,[61, 427, 413],⟨areaIndex (0,4,1),false,(392013/500000)⟩⟩, ⟨.polynomial 100,[493, 31, 470],⟨areaIndex (0,2,4),true,(409579/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(409579/1000000)⟩, ⟨areaIndex (0,4,1),false,(392013/500000)⟩, ⟨areaIndex (4,1,9),true,(367273/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(64793/500000)⟩, ⟨areaIndex (2,8,9),true,(175381/1000000)⟩, ⟨areaIndex (4,7,9),true,(222877/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(10289/62500)⟩, ⟨areaIndex (4,5,9),true,(134139/500000)⟩, ⟨areaIndex (0,4,9),true,(62733/200000)⟩,
    ⟨areaIndex (1,8,9),true,(25331/200000)⟩, ⟨areaIndex (3,8,9),true,(27391/250000)⟩, ⟨areaIndex (1,8,9),true,(63263/500000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 130,[58, 54, 407],⟨areaIndex (0,3,4),true,(538901/1000000)⟩⟩, ⟨.polynomial 54,[491, 31, 18],⟨areaIndex (0,3,5),true,(403999/1000000)⟩⟩,
    ⟨.polynomial 55,[492, 31, 454],⟨areaIndex (0,3,1),true,(370557/1000000)⟩⟩, ⟨.polynomial 102,[493, 31, 453],⟨areaIndex (0,3,7),true,(63863/200000)⟩⟩,
    ⟨.polynomial 56,[494, 484, 30],⟨areaIndex (0,3,8),true,(332761/1000000)⟩⟩, ⟨.polynomial 125,[0, 11, 395],⟨areaIndex (0,3,9),true,(87781/250000)⟩⟩,
    ⟨.polynomial 103,[39, 21, 24],⟨areaIndex (0,4,1),true,(113203/200000)⟩⟩, ⟨.polynomial 103,[8, 22, 25],⟨areaIndex (0,4,7),false,(463763/1000000)⟩⟩,
    ⟨.polynomial 104,[16, 14, 451],⟨areaIndex (0,4,8),true,(571289/1000000)⟩⟩, ⟨.polynomial 126,[492, 24, 450],⟨areaIndex (0,5,1),true,(160369/500000)⟩⟩,
    ⟨.polynomial 105,[25, 41, 444],⟨areaIndex (0,1,8),true,(543893/1000000)⟩⟩, ⟨.polynomial 131,[485, 428, 25],⟨areaIndex (2,7,8),true,(443993/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(443993/1000000)⟩, ⟨areaIndex (0,1,8),true,(543893/1000000)⟩, ⟨areaIndex (0,5,1),true,(160369/500000)⟩,
    ⟨areaIndex (0,4,8),true,(571289/1000000)⟩, ⟨areaIndex (0,4,7),false,(463763/1000000)⟩, ⟨areaIndex (0,4,1),true,(113203/200000)⟩,
    ⟨areaIndex (0,3,9),true,(87781/250000)⟩, ⟨areaIndex (0,3,8),true,(332761/1000000)⟩, ⟨areaIndex (0,3,7),true,(63863/200000)⟩,
    ⟨areaIndex (0,3,1),true,(370557/1000000)⟩, ⟨areaIndex (0,3,5),true,(403999/1000000)⟩, ⟨areaIndex (0,3,4),true,(538901/1000000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 132,[31, 0, 446],⟨areaIndex (2,1,8),true,(694287/1000000)⟩⟩, ⟨.polynomial 133,[421, 59, 416],⟨areaIndex (3,4,5),false,(161181/200000)⟩⟩,
    ⟨.polynomial 107,[421, 59, 56],⟨areaIndex (3,4,1),true,(705279/1000000)⟩⟩, ⟨.polynomial 117,[469, 25, 458],⟨areaIndex (3,4,8),true,(73891/250000)⟩⟩,
    ⟨.polynomial 63,[32, 467, 457],⟨areaIndex (3,5,1),true,(355291/1000000)⟩⟩, ⟨.polynomial 64,[468, 31, 451],⟨areaIndex (3,1,8),true,(490493/1000000)⟩⟩,
    ⟨.polynomial 65,[330, 408, 21],⟨areaIndex (3,1,8),false,(617241/1000000)⟩⟩, ⟨.polynomial 66,[26, 462, 457],⟨areaIndex (4,5,8),true,(227139/500000)⟩⟩,
    ⟨.polynomial 67,[22, 463, 23],⟨areaIndex (4,1,8),true,(589859/1000000)⟩⟩, ⟨.polynomial 67,[422, 464, 24],⟨areaIndex (4,1,9),false,(102157/200000)⟩⟩,
    ⟨.polynomial 69,[27, 465, 452],⟨areaIndex (4,7,8),true,(408877/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[21, 46, 36, 422, 421, 420, 419],⟨areaIndex (0,5,9),true,(419741/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(419741/1000000)⟩, ⟨areaIndex (4,7,8),true,(408877/1000000)⟩, ⟨areaIndex (4,1,9),false,(102157/200000)⟩,
    ⟨areaIndex (4,1,8),true,(589859/1000000)⟩, ⟨areaIndex (4,5,8),true,(227139/500000)⟩, ⟨areaIndex (3,1,8),false,(617241/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(490493/1000000)⟩, ⟨areaIndex (3,5,1),true,(355291/1000000)⟩, ⟨areaIndex (3,4,8),true,(73891/250000)⟩,
    ⟨areaIndex (3,4,1),true,(705279/1000000)⟩, ⟨areaIndex (3,4,5),false,(161181/200000)⟩, ⟨areaIndex (2,1,8),true,(694287/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[20, 57, 55, 423, 422, 421, 420],⟨areaIndex (0,7,9),true,(57003/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[20, 448, 424, 423, 422, 421],⟨areaIndex (0,8,9),false,(47801/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[12, 431, 425, 424, 423, 422],⟨areaIndex (3,5,9),false,(52683/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[435, 8, 426, 425, 424, 423],⟨areaIndex (3,1,9),false,(149993/250000)⟩⟩,
    ⟨.polynomial 76,[43, 3, 461],⟨areaIndex (0,1,9),true,(512753/1000000)⟩⟩, ⟨.polynomial 7,[10, 480, 463],⟨areaIndex (3,7,8),false,(431241/1000000)⟩⟩,
    ⟨.polynomial 79,[29, 513, 26, 53, 457],⟨areaIndex (0,4,7),true,(69011/250000)⟩⟩, ⟨.polynomial 81,[30, 511, 521, 22, 456],⟨areaIndex (0,4,6),true,(2357/10000)⟩⟩,
    ⟨.polynomial 9,[28, 23, 27, 1, 460],⟨areaIndex (0,7,8),true,(43363/125000)⟩⟩, ⟨.polynomial 10,[30, 513, 523, 22, 458],⟨areaIndex (0,1,6),true,(6067/31250)⟩⟩,
    ⟨.polynomial 82,[524, 1, 30, 514, 459],⟨areaIndex (0,6,7),true,(70721/500000)⟩⟩, ⟨.polynomial 127,[32, 19, 30, 20, 16],⟨areaIndex (0,3,4),true,(557663/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(557663/1000000)⟩, ⟨areaIndex (0,6,7),true,(70721/500000)⟩, ⟨areaIndex (0,1,6),true,(6067/31250)⟩,
    ⟨areaIndex (0,7,8),true,(43363/125000)⟩, ⟨areaIndex (0,4,6),true,(2357/10000)⟩, ⟨areaIndex (0,4,7),true,(69011/250000)⟩,
    ⟨areaIndex (3,7,8),false,(431241/1000000)⟩, ⟨areaIndex (0,1,9),true,(512753/1000000)⟩, ⟨areaIndex (3,1,9),false,(149993/250000)⟩,
    ⟨areaIndex (3,5,9),false,(52683/100000)⟩, ⟨areaIndex (0,8,9),false,(47801/200000)⟩, ⟨areaIndex (0,7,9),true,(57003/200000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 86,[526, 18, 31, 488, 462],⟨areaIndex (3,6,8),true,(151857/1000000)⟩⟩, ⟨.polynomial 88,[1, 14, 6, 21, 460],⟨areaIndex (3,4,7),true,(213383/500000)⟩⟩,
    ⟨.polynomial 110,[31, 18, 29, 486, 439],⟨areaIndex (0,4,5),true,(423057/1000000)⟩⟩, ⟨.polynomial 119,[487, 16, 19, 57, 440],⟨areaIndex (4,5,7),true,(166771/1000000)⟩⟩,
    ⟨.polynomial 128,[30, 19, 29, 488, 41],⟨areaIndex (5,1,8),true,(305821/1000000)⟩⟩, ⟨.polynomial 121,[26, 475, 492, 20, 22],⟨areaIndex (4,1,7),true,(195139/1000000)⟩⟩,
    ⟨.polynomial 134,[25, 476, 493, 1, 23],⟨areaIndex (5,1,7),true,(9961/100000)⟩⟩, ⟨.polynomial 37,[39, 3, 526, 5, 35],⟨areaIndex (3,5,7),true,(200407/1000000)⟩⟩,
    ⟨.polynomial 112,[40, 478, 11, 495, 14],⟨areaIndex (0,1,7),true,(71837/500000)⟩⟩, ⟨.polynomial 135,[40, 24, 34, 29, 26],⟨areaIndex (0,4,8),true,(14461/25000)⟩⟩,
    ⟨.polynomial 135,[41, 25, 35, 30, 469],⟨areaIndex (3,1,8),true,(492149/1000000)⟩⟩, ⟨.polynomial 95,[42, 24, 14, 31, 470],⟨areaIndex (3,7,8),true,(328879/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(328879/1000000)⟩, ⟨areaIndex (3,1,8),true,(492149/1000000)⟩, ⟨areaIndex (0,4,8),true,(14461/25000)⟩,
    ⟨areaIndex (0,1,7),true,(71837/500000)⟩, ⟨areaIndex (3,5,7),true,(200407/1000000)⟩, ⟨areaIndex (5,1,7),true,(9961/100000)⟩,
    ⟨areaIndex (4,1,7),true,(195139/1000000)⟩, ⟨areaIndex (5,1,8),true,(305821/1000000)⟩, ⟨areaIndex (4,5,7),true,(166771/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(423057/1000000)⟩, ⟨areaIndex (3,4,7),true,(213383/500000)⟩, ⟨areaIndex (3,6,8),true,(151857/1000000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 113,[2, 51, 37, 491, 449],⟨areaIndex (0,8,9),true,(171181/1000000)⟩⟩, ⟨.polynomial 43,[36, 487, 53, 8, 461],⟨areaIndex (1,8,9),true,(131879/1000000)⟩⟩,
    ⟨.polynomial 136,[34, 9, 3, 30, 451],⟨areaIndex (3,5,8),true,(107027/250000)⟩⟩, ⟨.polynomial 137,[35, 489, 0, 494, 441],⟨areaIndex (4,5,8),true,(230073/500000)⟩⟩,
    ⟨.polynomial 114,[36, 2, 5, 495, 453],⟨areaIndex (3,8,9),true,(2889/25000)⟩⟩, ⟨.polynomial 138,[2, 487, 5, 12, 34],⟨areaIndex (5,7,8),true,(227451/1000000)⟩⟩,
    ⟨.polynomial 129,[7, 492, 1, 13, 459],⟨areaIndex (1,8,9),true,(68909/500000)⟩⟩, ⟨.polynomial 139,[7, 493, 2, 1, 460],⟨areaIndex (7,8,9),true,(96629/1000000)⟩⟩,
    ⟨.polynomial 45,[50, 499, 7, 510, 446],⟨areaIndex (0,4,9),true,(332107/1000000)⟩⟩, ⟨.polynomial 122,[0, 495, 33, 500, 31],⟨areaIndex (4,5,9),true,(292553/1000000)⟩⟩,
    ⟨.polynomial 47,[1, 3, 29, 501, 36],⟨areaIndex (0,8,9),true,(91483/500000)⟩⟩, ⟨.polynomial 47,[2, 4, 30, 502, 33],⟨areaIndex (4,1,9),true,(195511/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(195511/500000)⟩, ⟨areaIndex (0,8,9),true,(91483/500000)⟩, ⟨areaIndex (4,5,9),true,(292553/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(332107/1000000)⟩, ⟨areaIndex (7,8,9),true,(96629/1000000)⟩, ⟨areaIndex (1,8,9),true,(68909/500000)⟩,
    ⟨areaIndex (5,7,8),true,(227451/1000000)⟩, ⟨areaIndex (3,8,9),true,(2889/25000)⟩, ⟨areaIndex (4,5,8),true,(230073/500000)⟩,
    ⟨areaIndex (3,5,8),true,(107027/250000)⟩, ⟨areaIndex (1,8,9),true,(131879/1000000)⟩, ⟨areaIndex (0,8,9),true,(171181/1000000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 123,[3, 4, 35, 503, 34],⟨areaIndex (4,7,9),true,(61293/250000)⟩⟩, ⟨.polynomial 115,[61, 490, 476],⟨areaIndex (0,4,1),false,(386493/500000)⟩⟩,
    ⟨.polynomial 100,[556, 30, 533],⟨areaIndex (0,2,4),true,(4217/10000)⟩⟩, ⟨.polynomial 130,[58, 17, 470],⟨areaIndex (0,3,4),true,(28947/50000)⟩⟩,
    ⟨.polynomial 55,[554, 30, 516],⟨areaIndex (0,3,1),true,(23759/62500)⟩⟩, ⟨.polynomial 102,[555, 30, 515],⟨areaIndex (0,3,7),true,(163721/500000)⟩⟩,
    ⟨.polynomial 56,[556, 546, 29],⟨areaIndex (0,3,8),true,(337857/1000000)⟩⟩, ⟨.polynomial 125,[0, 8, 457],⟨areaIndex (0,3,9),true,(187281/500000)⟩⟩,
    ⟨.polynomial 103,[37, 23, 26],⟨areaIndex (0,4,1),true,(614857/1000000)⟩⟩, ⟨.polynomial 103,[7, 24, 27],⟨areaIndex (0,4,7),false,(434173/1000000)⟩⟩,
    ⟨.polynomial 126,[553, 25, 27],⟨areaIndex (0,5,1),true,(84071/250000)⟩⟩, ⟨.polynomial 105,[26, 38, 505],⟨areaIndex (0,1,8),true,(291789/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(291789/500000)⟩, ⟨areaIndex (0,5,1),true,(84071/250000)⟩, ⟨areaIndex (0,4,7),false,(434173/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(614857/1000000)⟩, ⟨areaIndex (0,3,9),true,(187281/500000)⟩, ⟨areaIndex (0,3,8),true,(337857/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(163721/500000)⟩, ⟨areaIndex (0,3,1),true,(23759/62500)⟩, ⟨areaIndex (0,3,4),true,(28947/50000)⟩,
    ⟨areaIndex (0,2,4),true,(4217/10000)⟩, ⟨areaIndex (0,4,1),false,(386493/500000)⟩, ⟨areaIndex (4,7,9),true,(61293/250000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 133,[480, 55, 475],⟨areaIndex (3,4,5),false,(155893/200000)⟩⟩, ⟨.polynomial 140,[480, 22, 21],⟨areaIndex (3,4,5),true,(555993/1000000)⟩⟩,
    ⟨.polynomial 117,[528, 21, 517],⟨areaIndex (3,4,8),true,(7539/25000)⟩⟩, ⟨.polynomial 141,[48, 465, 513],⟨areaIndex (3,5,8),false,(580091/1000000)⟩⟩,
    ⟨.polynomial 64,[527, 28, 510],⟨areaIndex (3,1,8),true,(514879/1000000)⟩⟩, ⟨.polynomial 65,[49, 467, 22],⟨areaIndex (3,1,8),false,(121683/200000)⟩⟩,
    ⟨.polynomial 142,[481, 479, 37],⟨areaIndex (4,5,8),false,(76589/125000)⟩⟩, ⟨.polynomial 66,[21, 522, 517],⟨areaIndex (4,5,8),true,(478553/1000000)⟩⟩,
    ⟨.polynomial 67,[20, 523, 25],⟨areaIndex (4,1,8),true,(7773/12500)⟩⟩, ⟨.polynomial 67,[482, 524, 26],⟨areaIndex (4,1,9),false,(502553/1000000)⟩⟩,
    ⟨.polynomial 69,[21, 525, 26],⟨areaIndex (4,7,8),true,(434801/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[17, 52, 50, 482, 481, 480, 479],⟨areaIndex (0,7,9),true,(309387/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(309387/1000000)⟩, ⟨areaIndex (4,7,8),true,(434801/1000000)⟩, ⟨areaIndex (4,1,9),false,(502553/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(7773/12500)⟩, ⟨areaIndex (4,5,8),true,(478553/1000000)⟩, ⟨areaIndex (4,5,8),false,(76589/125000)⟩,
    ⟨areaIndex (3,1,8),false,(121683/200000)⟩, ⟨areaIndex (3,1,8),true,(514879/1000000)⟩, ⟨areaIndex (3,5,8),false,(580091/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(7539/25000)⟩, ⟨areaIndex (3,4,5),true,(555993/1000000)⟩, ⟨areaIndex (3,4,5),false,(155893/200000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[17, 507, 483, 482, 481, 480],⟨areaIndex (0,8,9),false,(47523/200000)⟩⟩, ⟨.polynomial 73,[17, 26],⟨areaIndex (0,4,9),true,(83629/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[13, 10, 485, 484, 483, 482],⟨areaIndex (3,5,9),false,(512509/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[495, 9, 486, 485, 484, 483],⟨areaIndex (3,1,9),false,(119513/200000)⟩⟩,
    ⟨.polynomial 75,[2, 29, 531],⟨areaIndex (0,4,8),true,(305241/500000)⟩⟩, ⟨.polynomial 76,[44, 5, 522],⟨areaIndex (0,1,9),true,(546061/1000000)⟩⟩,
    ⟨.polynomial 7,[12, 541, 524],⟨areaIndex (3,7,8),false,(84483/200000)⟩⟩, ⟨.polynomial 79,[27, 574, 25, 52, 518],⟨areaIndex (0,4,7),true,(62457/200000)⟩⟩,
    ⟨.polynomial 9,[26, 3, 25, 0, 520],⟨areaIndex (0,7,8),true,(193137/500000)⟩⟩, ⟨.polynomial 10,[28, 573, 583, 21, 518],⟨areaIndex (0,1,6),true,(51151/250000)⟩⟩,
    ⟨.polynomial 82,[584, 1, 28, 574, 519],⟨areaIndex (0,6,7),true,(75763/500000)⟩⟩, ⟨.polynomial 143,[31, 51, 29, 21, 522],⟨areaIndex (3,4,7),true,(241947/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(241947/500000)⟩, ⟨areaIndex (0,6,7),true,(75763/500000)⟩, ⟨areaIndex (0,1,6),true,(51151/250000)⟩,
    ⟨areaIndex (0,7,8),true,(193137/500000)⟩, ⟨areaIndex (0,4,7),true,(62457/200000)⟩, ⟨areaIndex (3,7,8),false,(84483/200000)⟩,
    ⟨areaIndex (0,1,9),true,(546061/1000000)⟩, ⟨areaIndex (0,4,8),true,(305241/500000)⟩, ⟨areaIndex (3,1,9),false,(119513/200000)⟩,
    ⟨areaIndex (3,5,9),false,(512509/1000000)⟩, ⟨areaIndex (0,4,9),true,(83629/250000)⟩, ⟨areaIndex (0,8,9),false,(47523/200000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 144,[30, 21, 29, 0, 5],⟨areaIndex (0,3,4),true,(155197/250000)⟩⟩, ⟨.polynomial 86,[587, 20, 30, 549, 523],⟨areaIndex (3,6,8),true,(31459/200000)⟩⟩,
    ⟨.polynomial 145,[1, 17, 29, 23, 521],⟨areaIndex (3,4,1),true,(49231/62500)⟩⟩, ⟨.polynomial 88,[2, 16, 7, 24, 522],⟨areaIndex (3,4,7),true,(501873/1000000)⟩⟩,
    ⟨.polynomial 110,[31, 20, 11, 548, 501],⟨areaIndex (0,4,5),true,(239317/500000)⟩⟩, ⟨.polynomial 119,[549, 18, 21, 59, 502],⟨areaIndex (4,5,7),true,(182473/1000000)⟩⟩,
    ⟨.polynomial 128,[31, 21, 30, 550, 40],⟨areaIndex (5,1,8),true,(17037/50000)⟩⟩, ⟨.polynomial 121,[4, 537, 554, 22, 25],⟨areaIndex (4,1,7),true,(6733/31250)⟩⟩,
    ⟨.polynomial 37,[38, 2, 587, 4, 34],⟨areaIndex (3,5,7),true,(245117/1000000)⟩⟩, ⟨.polynomial 112,[39, 539, 12, 556, 14],⟨areaIndex (0,1,7),true,(157133/1000000)⟩⟩,
    ⟨.polynomial 146,[589, 2, 0, 4, 36],⟨areaIndex (5,1,7),true,(11219/100000)⟩⟩, ⟨.polynomial 135,[40, 26, 35, 32, 29],⟨areaIndex (0,4,8),true,(634561/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(634561/1000000)⟩, ⟨areaIndex (5,1,7),true,(11219/100000)⟩, ⟨areaIndex (0,1,7),true,(157133/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(245117/1000000)⟩, ⟨areaIndex (4,1,7),true,(6733/31250)⟩, ⟨areaIndex (5,1,8),true,(17037/50000)⟩,
    ⟨areaIndex (4,5,7),true,(182473/1000000)⟩, ⟨areaIndex (0,4,5),true,(239317/500000)⟩, ⟨areaIndex (3,4,7),true,(501873/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(49231/62500)⟩, ⟨areaIndex (3,6,8),true,(31459/200000)⟩, ⟨areaIndex (0,3,4),true,(155197/250000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 135,[41, 27, 36, 33, 531],⟨areaIndex (3,1,8),true,(532177/1000000)⟩⟩, ⟨.polynomial 95,[532, 18, 16, 34, 42],⟨areaIndex (4,7,8),false,(562259/1000000)⟩⟩,
    ⟨.polynomial 97,[2, 7, 38, 30, 511],⟨areaIndex (0,5,8),true,(337819/500000)⟩⟩, ⟨.polynomial 147,[3, 549, 0, 554, 32],⟨areaIndex (0,8,9),true,(198867/1000000)⟩⟩,
    ⟨.polynomial 147,[4, 550, 1, 555, 27],⟨areaIndex (4,5,8),true,(256399/500000)⟩⟩, ⟨.polynomial 148,[41, 551, 1, 10, 534],⟨areaIndex (1,8,9),true,(149101/1000000)⟩⟩,
    ⟨.polynomial 136,[39, 11, 5, 1, 515],⟨areaIndex (3,5,8),true,(512227/1000000)⟩⟩, ⟨.polynomial 137,[40, 553, 0, 558, 505],⟨areaIndex (4,5,8),true,(258723/500000)⟩⟩,
    ⟨.polynomial 114,[41, 2, 7, 559, 517],⟨areaIndex (3,8,9),true,(32199/250000)⟩⟩, ⟨.polynomial 129,[8, 555, 0, 14, 41],⟨areaIndex (1,8,9),true,(40243/250000)⟩⟩,
    ⟨.polynomial 45,[50, 561, 6, 572, 508],⟨areaIndex (0,4,9),true,(182307/500000)⟩⟩, ⟨.polynomial 149,[51, 1, 29, 2, 31],⟨areaIndex (0,8,9),true,(109297/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(109297/500000)⟩, ⟨areaIndex (0,4,9),true,(182307/500000)⟩, ⟨areaIndex (1,8,9),true,(40243/250000)⟩,
    ⟨areaIndex (3,8,9),true,(32199/250000)⟩, ⟨areaIndex (4,5,8),true,(258723/500000)⟩, ⟨areaIndex (3,5,8),true,(512227/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(149101/1000000)⟩, ⟨areaIndex (4,5,8),true,(256399/500000)⟩, ⟨areaIndex (0,8,9),true,(198867/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(337819/500000)⟩, ⟨areaIndex (4,7,8),false,(562259/1000000)⟩, ⟨areaIndex (3,1,8),true,(532177/1000000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 149,[52, 2, 30, 3, 35],⟨areaIndex (3,1,9),true,(549731/1000000)⟩⟩, ⟨.polynomial 149,[36, 33, 53, 3, 4],⟨areaIndex (0,1,9),false,(634309/1000000)⟩⟩,
    ⟨.polynomial 47,[37, 40, 32, 565, 3],⟨areaIndex (1,8,9),false,(47057/250000)⟩⟩, ⟨.polynomial 124,[577, 5, 2, 566, 41],⟨areaIndex (3,8,9),true,(131519/1000000)⟩⟩,
    ⟨.polynomial 150,[37, 1, 3, 562, 0],⟨areaIndex (5,1,9),false,(344769/1000000)⟩⟩, ⟨.polynomial 115,[554, 56, 540],⟨areaIndex (0,2,4),false,(141927/250000)⟩⟩,
    ⟨.polynomial 115,[63, 555, 541],⟨areaIndex (0,4,1),false,(152173/200000)⟩⟩, ⟨.polynomial 100,[1, 621, 598],⟨areaIndex (0,4,6),false,(95427/250000)⟩⟩,
    ⟨.polynomial 130,[61, 20, 535],⟨areaIndex (0,3,4),true,(640157/1000000)⟩⟩, ⟨.polynomial 55,[619, 35, 581],⟨areaIndex (0,3,1),true,(97651/250000)⟩⟩,
    ⟨.polynomial 102,[620, 35, 580],⟨areaIndex (0,3,7),true,(168763/500000)⟩⟩, ⟨.polynomial 56,[621, 611, 33],⟨areaIndex (0,3,8),true,(68659/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(68659/200000)⟩, ⟨areaIndex (0,3,7),true,(168763/500000)⟩, ⟨areaIndex (0,3,1),true,(97651/250000)⟩,
    ⟨areaIndex (0,3,4),true,(640157/1000000)⟩, ⟨areaIndex (0,4,6),false,(95427/250000)⟩, ⟨areaIndex (0,4,1),false,(152173/200000)⟩,
    ⟨areaIndex (0,2,4),false,(141927/250000)⟩, ⟨areaIndex (5,1,9),false,(344769/1000000)⟩, ⟨areaIndex (3,8,9),true,(131519/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(47057/250000)⟩, ⟨areaIndex (0,1,9),false,(634309/1000000)⟩, ⟨areaIndex (3,1,9),true,(549731/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 125,[0, 12, 522],⟨areaIndex (0,3,9),true,(103907/250000)⟩⟩, ⟨.polynomial 126,[616, 27, 26],⟨areaIndex (0,5,1),true,(362323/1000000)⟩⟩,
    ⟨.polynomial 151,[0, 12, 9],⟨areaIndex (0,5,9),false,(123351/200000)⟩⟩, ⟨.polynomial 152,[0, 50, 573],⟨areaIndex (0,5,8),false,(76137/100000)⟩⟩,
    ⟨.polynomial 153,[14, 51, 18],⟨areaIndex (0,1,8),false,(88869/125000)⟩⟩, ⟨.polynomial 63,[32, 588, 30],⟨areaIndex (3,5,1),true,(450307/1000000)⟩⟩,
    ⟨.polynomial 154,[0, 23, 60],⟨areaIndex (5,1,8),true,(354119/1000000)⟩⟩, ⟨.polynomial 142,[542, 23, 0],⟨areaIndex (4,1,8),true,(343201/500000)⟩⟩,
    ⟨.polynomial 155,[0, 30, 574],⟨areaIndex (4,1,7),true,(217143/1000000)⟩⟩, ⟨.polynomial 73,[8, 21],⟨areaIndex (0,4,9),true,(380533/1000000)⟩⟩,
    ⟨.polynomial 156,[15, 36, 1],⟨areaIndex (0,4,7),false,(386589/1000000)⟩⟩, ⟨.polynomial 75,[1, 23, 586],⟨areaIndex (0,4,8),true,(692127/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(692127/1000000)⟩, ⟨areaIndex (0,4,7),false,(386589/1000000)⟩, ⟨areaIndex (0,4,9),true,(380533/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(217143/1000000)⟩, ⟨areaIndex (4,1,8),true,(343201/500000)⟩, ⟨areaIndex (5,1,8),true,(354119/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(450307/1000000)⟩, ⟨areaIndex (0,1,8),false,(88869/125000)⟩, ⟨areaIndex (0,5,8),false,(76137/100000)⟩,
    ⟨areaIndex (0,5,9),false,(123351/200000)⟩, ⟨areaIndex (0,5,1),true,(362323/1000000)⟩, ⟨areaIndex (0,3,9),true,(103907/250000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 157,[7, 38, 578],⟨areaIndex (0,7,8),false,(460819/1000000)⟩⟩, ⟨.polynomial 158,[572, 18, 15, 44, 11],⟨areaIndex (0,3,4),false,(48599/62500)⟩⟩,
    ⟨.polynomial 79,[17, 629, 15, 45, 3],⟨areaIndex (0,3,5),true,(571889/1000000)⟩⟩, ⟨.polynomial 79,[18, 630, 16, 46, 574],⟨areaIndex (0,4,7),true,(71781/200000)⟩⟩,
    ⟨.polynomial 80,[1, 4, 16, 47, 12],⟨areaIndex (0,3,4),true,(73569/100000)⟩⟩, ⟨.polynomial 81,[0, 629, 639, 5, 21],⟨areaIndex (0,3,8),true,(2783/8000)⟩⟩,
    ⟨.polynomial 9,[19, 6, 0, 2, 5],⟨areaIndex (0,3,4),true,(388943/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(388943/500000)⟩, ⟨areaIndex (0,3,8),true,(2783/8000)⟩, ⟨areaIndex (0,3,4),true,(73569/100000)⟩,
    ⟨areaIndex (0,4,7),true,(71781/200000)⟩, ⟨areaIndex (0,3,5),true,(571889/1000000)⟩, ⟨areaIndex (0,3,4),false,(48599/62500)⟩,
    ⟨areaIndex (0,7,8),false,(460819/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  have hb2 := replay_sound hs hx hrel hb1 areaSteps2_checked
  have hb3 := replay_sound hs hx hrel hb2 areaSteps3_checked
  have hb4 := replay_sound hs hx hrel hb3 areaSteps4_checked
  have hb5 := replay_sound hs hx hrel hb4 areaSteps5_checked
  have hb6 := replay_sound hs hx hrel hb5 areaSteps6_checked
  have hb7 := replay_sound hs hx hrel hb6 areaSteps7_checked
  have hb8 := replay_sound hs hx hrel hb7 areaSteps8_checked
  have hb9 := replay_sound hs hx hrel hb8 areaSteps9_checked
  have hb10 := replay_sound hs hx hrel hb9 areaSteps10_checked
  have hb11 := replay_sound hs hx hrel hb10 areaSteps11_checked
  have hb12 := replay_sound hs hx hrel hb11 areaSteps12_checked
  have hb13 := replay_sound hs hx hrel hb12 areaSteps13_checked
  have hb14 := replay_sound hs hx hrel hb13 areaSteps14_checked
  have hb15 := replay_sound hs hx hrel hb14 areaSteps15_checked
  have hb16 := replay_sound hs hx hrel hb15 areaSteps16_checked
  have hb17 := replay_sound hs hx hrel hb16 areaSteps17_checked
  have hb18 := replay_sound hs hx hrel hb17 areaSteps18_checked
  have hb19 := replay_sound hs hx hrel hb18 areaSteps19_checked
  have hb20 := replay_sound hs hx hrel hb19 areaSteps20_checked
  have hb21 := replay_sound hs hx hrel hb20 areaSteps21_checked
  have hb22 := replay_sound hs hx hrel hb21 areaSteps22_checked
  have hb23 := replay_sound hs hx hrel hb22 areaSteps23_checked
  have hb24 := replay_sound hs hx hrel hb23 areaSteps24_checked
  have hb25 := replay_sound hs hx hrel hb24 areaSteps25_checked
  have hb26 := replay_sound hs hx hrel hb25 areaSteps26_checked
  have hb27 := replay_sound hs hx hrel hb26 areaSteps27_checked
  have hb28 := replay_sound hs hx hrel hb27 areaSteps28_checked
  have hb29 := replay_sound hs hx hrel hb28 areaSteps29_checked
  have hb30 := replay_sound hs hx hrel hb29 areaSteps30_checked
  have hb31 := replay_sound hs hx hrel hb30 areaSteps31_checked
  have hb32 := replay_sound hs hx hrel hb31 areaSteps32_checked
  have hb33 := replay_sound hs hx hrel hb32 areaSteps33_checked
  have hb34 := replay_sound hs hx hrel hb33 areaSteps34_checked
  have hb35 := replay_sound hs hx hrel hb34 areaSteps35_checked
  have hb36 := replay_sound hs hx hrel hb35 areaSteps36_checked
  have hb37 := replay_sound hs hx hrel hb36 areaSteps37_checked
  have hb38 := replay_sound hs hx hrel hb37 areaSteps38_checked
  have hb39 := replay_sound hs hx hrel hb38 areaSteps39_checked
  have hb40 := replay_sound hs hx hrel hb39 areaSteps40_checked
  have hb41 := replay_sound hs hx hrel hb40 areaSteps41_checked
  have hb42 := replay_sound hs hx hrel hb41 areaSteps42_checked
  have hb43 := replay_sound hs hx hrel hb42 areaSteps43_checked
  have hb44 := replay_sound hs hx hrel hb43 areaSteps44_checked
  have hb45 := replay_sound hs hx hrel hb44 areaSteps45_checked
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,3,4)) (low := (388943/500000)) (high := (48599/62500)) hb45
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmmppppmmpp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
