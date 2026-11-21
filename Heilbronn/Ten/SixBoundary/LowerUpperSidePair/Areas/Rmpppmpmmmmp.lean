module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmpmmmmp

/-! Scalar-area row `rmpppmpmmmmp` of the six-contact BIRR proof. -/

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

namespace rmpppmpmmmmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (1,6,8),false,(1697845810031659129/2459523134761000000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,8),false,(23259798835491/40647145000000)⟩,
    ⟨areaIndex (0,2,1),false,(893109/4646561)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,1,7),true,(279/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (1,6,8) true ((1697845810031659129/2459523134761000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,2,8) true ((23259798835491/40647145000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC016 p),
    cap_seed hs (0,2,1) true ((893109/4646561)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.originalDomain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,1) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,3,8) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,4,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,4,5) 7)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (2,5,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (3,4,8) 9)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.fan (3,5,8) 9)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.fan (3,1,8) 9)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,0,4,5,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,2,5,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨3,4,7,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,2,4,1⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨5,2,1,7,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨6,0,3,1,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨6,0,3,7,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,2,3,7,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨6,2,5,7,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨7,0,2,4,1⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨8,2,3,5,7⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,2,5,1,7⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨8,2,1,6,9⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,3,6,7,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (0,2,4,6))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (0,2,6,8))

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.affine (0,3,5,6))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (0,3,1,6))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (0,3,6,7))

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.affine (0,4,5,7))

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.affine (0,4,1,7))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (0,5,8,9))

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.affine (0,1,8,9))

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.affine (0,7,8,9))

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.affine (2,4,5,7))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.affine (2,5,6,7))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (2,5,6,8))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (2,1,8,9))

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.affine (2,7,8,9))

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.affine (3,7,8,9))

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.affine (4,5,8,9))

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.affine (4,1,8,9))

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.affine (5,6,8,9))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.affine (1,6,8,9))

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.affine (6,7,8,9))

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.quad (0,3,8,9) [6] true)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.quad (4,5,9,8) [7] false)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.quad (4,1,9,8) [7] false)

def clause69 : Clause := [(rel69.index facts true).getD []]

def terms70 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply signed_clause hs terms70 _ (by decide +kernel)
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
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms71 : SignedPoly := [(-5,[(5,9,3)]), (-3,[(5,9,4)]), (-3,[(5,9,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply signed_clause hs terms71 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).1
  change min (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + min (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + min (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) ≤ 11*sarea (W 5) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 5) (W 9) (W 8) ≤ 5*sarea (W 5) (W 9) (W 8) := by
    have hd : 0 < sarea (W 5) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel72 : Relation := (.fan (0,2,9) 6)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.fan (0,4,8) 9)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (0,5,8) 9)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (0,1,8) 9)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (0,7,8) 9)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.fan (2,5,8) 6)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.fan (2,7,8) 9)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.fan (6,7,8) 9)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨2,0,5,1,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨1,0,4,7,8⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨6,0,3,1,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨6,2,1,7,8⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,2,5,6,9⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.plucker ⟨9,0,3,4,5⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨9,3,4,5,6⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.affine (0,2,1,6))

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.affine (0,2,1,8))

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (0,2,6,7))

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.affine (0,3,4,9))

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.affine (0,3,6,8))

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.affine (0,4,8,9))

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.affine (2,5,8,9))

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.affine (2,1,6,7))

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.affine (3,5,8,9))

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.affine (3,1,8,9))

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨0,3,5,6,8⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨1,0,3,5,8⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨8,0,5,1,7⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.affine (0,3,4,8))

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.affine (0,3,1,8))

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.affine (2,3,1,6))

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (3,4,8,9))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (4,5,7,8))

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.affine (4,1,7,8))

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨2,3,1,7,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨1,0,2,7,8⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.plucker ⟨6,0,2,3,8⟩)

def clause115 : Clause := [(rel115.index facts true).getD []]

def rel116 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause117 : Clause := [(rel117.index facts true).getD []]

def rel118 : Relation := (.affine (0,2,4,1))

def clause118 : Clause := [(rel118.index facts false).getD []]

def rel119 : Relation := (.affine (0,2,1,9))

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.affine (2,3,5,6))

def clause120 : Clause := [(rel120.index facts true).getD []]

def rel121 : Relation := (.affine (3,6,8,9))

def clause121 : Clause := [(rel121.index facts true).getD []]

def rel122 : Relation := (.affine (4,1,6,7))

def clause122 : Clause := [(rel122.index facts true).getD []]

def rel123 : Relation := (.fan (4,1,8) 7)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.fan (1,6,8) 9)

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.plucker ⟨4,0,1,7,8⟩)

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.plucker ⟨5,0,1,7,8⟩)

def clause126 : Clause := [(rel126.index facts false).getD []]

def rel127 : Relation := (.plucker ⟨1,0,5,7,8⟩)

def clause127 : Clause := [(rel127.index facts true).getD []]

def rel128 : Relation := (.plucker ⟨1,2,7,8,9⟩)

def clause128 : Clause := [(rel128.index facts true).getD []]

def rel129 : Relation := (.plucker ⟨8,0,2,1,9⟩)

def clause129 : Clause := [(rel129.index facts false).getD []]

def rel130 : Relation := (.affine (2,4,1,7))

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.affine (2,1,6,8))

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.affine (4,1,7,9))

def clause132 : Clause := [(rel132.index facts false).getD []]

def rel133 : Relation := (.fan (2,4,1) 7)

def clause133 : Clause := [(rel133.index facts true).getD []]

def rel134 : Relation := (.plucker ⟨2,1,6,7,8⟩)

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.plucker ⟨2,4,1,6,7⟩)

def clause138 : Clause := [(rel138.index facts true).getD []]

def rel139 : Relation := (.plucker ⟨9,2,1,6,8⟩)

def clause139 : Clause := [(rel139.index facts true).getD []]

def rel140 : Relation := (.affine (0,4,1,9))

def clause140 : Clause := [(rel140.index facts false).getD []]

def rel141 : Relation := (.affine (2,4,1,9))

def clause141 : Clause := [(rel141.index facts false).getD []]

def rel142 : Relation := (.fan (0,4,1) 7)

def clause142 : Clause := [(rel142.index facts true).getD []]

def rel143 : Relation := (.fan (2,5,9) 6)

def clause143 : Clause := [(rel143.index facts false).getD []]

def rel144 : Relation := (.plucker ⟨7,0,4,1,6⟩)

def clause144 : Clause := [(rel144.index facts false).getD []]

def rel145 : Relation := (.fan (2,4,1) 6)

def clause145 : Clause := [(rel145.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,9) [6] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,5,9,8) [7] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,1,9,8) [7] false (by decide +kernel),
    clause70_holds p hs,
    clause71_holds p hs,
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 true (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel),
    equation_clause hs rel118 false (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 true (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    equation_clause hs rel122 true (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 false (by decide) (by decide +kernel),
    equation_clause hs rel127 true (by decide) (by decide +kernel),
    equation_clause hs rel128 true (by decide) (by decide +kernel),
    equation_clause hs rel129 false (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 false (by decide) (by decide +kernel),
    equation_clause hs rel133 true (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 true (by decide) (by decide +kernel),
    equation_clause hs rel139 true (by decide) (by decide +kernel),
    equation_clause hs rel140 false (by decide) (by decide +kernel),
    equation_clause hs rel141 false (by decide) (by decide +kernel),
    equation_clause hs rel142 true (by decide) (by decide +kernel),
    equation_clause hs rel143 false (by decide) (by decide +kernel),
    equation_clause hs rel144 false (by decide) (by decide +kernel),
    equation_clause hs rel145 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 78, 70],⟨areaIndex (2,6,8),false,(386237/1000000)⟩⟩, ⟨.polynomial 1,[17, 75, 44],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩,
    ⟨.polynomial 2,[17, 76, 72],⟨areaIndex (3,6,8),false,(126023/500000)⟩⟩, ⟨.polynomial 3,[17, 75, 40],⟨areaIndex (0,5,7),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 4,[16, 62, 41],⟨areaIndex (2,4,7),false,(5243/10000)⟩⟩, ⟨.polynomial 4,[17, 67, 42],⟨areaIndex (2,5,7),false,(7103/10000)⟩⟩,
    ⟨.polynomial 5,[15, 57, 31],⟨areaIndex (2,5,9),false,(7103/10000)⟩⟩, ⟨.polynomial 6,[14, 46, 36],⟨areaIndex (3,4,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 6,[15, 55, 37],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 6,[16, 56, 48],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 7,[16, 49, 35],⟨areaIndex (3,5,9),false,(201267/500000)⟩⟩, ⟨.polynomial 8,[16, 50, 34],⟨areaIndex (3,1,9),false,(433419/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(433419/1000000)⟩, ⟨areaIndex (3,5,9),false,(201267/500000)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,4,9),false,(146261/1000000)⟩, ⟨areaIndex (2,5,9),false,(7103/10000)⟩,
    ⟨areaIndex (2,5,7),false,(7103/10000)⟩, ⟨areaIndex (2,4,7),false,(5243/10000)⟩, ⟨areaIndex (0,5,7),false,(570997/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(126023/500000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩, ⟨areaIndex (2,6,8),false,(386237/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 9,[92, 73, 87, 75, 5],⟨areaIndex (0,2,4),true,(142387/500000)⟩⟩, ⟨.polynomial 9,[93, 74, 88, 76, 32],⟨areaIndex (2,5,9),true,(299601/1000000)⟩⟩,
    ⟨.polynomial 10,[93, 71, 90, 74, 22],⟨areaIndex (0,2,5),true,(19519/200000)⟩⟩, ⟨.polynomial 11,[78, 68, 77, 74, 9],⟨areaIndex (2,4,6),true,(51521/500000)⟩⟩,
    ⟨.polynomial 12,[75, 68, 73, 69, 10],⟨areaIndex (2,6,8),true,(25479/200000)⟩⟩, ⟨.polynomial 13,[84, 65, 82, 67, 23],⟨areaIndex (2,3,4),true,(3527/20000)⟩⟩,
    ⟨.polynomial 14,[85, 58, 83, 63, 24],⟨areaIndex (2,3,7),true,(73479/500000)⟩⟩, ⟨.polynomial 15,[68, 58, 66, 59, 26],⟨areaIndex (3,7,9),true,(104123/1000000)⟩⟩,
    ⟨.polynomial 16,[7, 57, 92, 83, 34],⟨areaIndex (2,4,7),true,(60123/500000)⟩⟩, ⟨.polynomial 17,[3, 52, 5, 69, 31],⟨areaIndex (3,4,6),true,(2997/25000)⟩⟩,
    ⟨.polynomial 18,[7, 60, 93, 85, 36],⟨areaIndex (2,5,1),true,(389/4000)⟩⟩, ⟨.polynomial 19,[90, 49, 81, 67, 32],⟨areaIndex (3,5,7),true,(28949/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(28949/250000)⟩, ⟨areaIndex (2,5,1),true,(389/4000)⟩, ⟨areaIndex (3,4,6),true,(2997/25000)⟩,
    ⟨areaIndex (2,4,7),true,(60123/500000)⟩, ⟨areaIndex (3,7,9),true,(104123/1000000)⟩, ⟨areaIndex (2,3,7),true,(73479/500000)⟩,
    ⟨areaIndex (2,3,4),true,(3527/20000)⟩, ⟨areaIndex (2,6,8),true,(25479/200000)⟩, ⟨areaIndex (2,4,6),true,(51521/500000)⟩,
    ⟨areaIndex (0,2,5),true,(19519/200000)⟩, ⟨areaIndex (2,5,9),true,(299601/1000000)⟩, ⟨areaIndex (0,2,4),true,(142387/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 20,[1, 50, 81, 52, 18],⟨areaIndex (5,1,8),true,(51799/500000)⟩⟩, ⟨.polynomial 21,[99, 56, 95, 3, 22],⟨areaIndex (0,4,6),true,(73589/500000)⟩⟩,
    ⟨.polynomial 22,[100, 53, 96, 72, 23],⟨areaIndex (0,5,6),true,(6863/50000)⟩⟩, ⟨.polynomial 23,[101, 51, 97, 70, 24],⟨areaIndex (0,1,6),true,(6863/50000)⟩⟩,
    ⟨.polynomial 23,[102, 52, 98, 71, 26],⟨areaIndex (3,6,8),true,(27183/250000)⟩⟩, ⟨.polynomial 24,[103, 51, 99, 71, 26],⟨areaIndex (0,6,7),true,(6863/50000)⟩⟩,
    ⟨.polynomial 25,[96, 52, 83, 1, 29],⟨areaIndex (3,6,7),true,(93359/1000000)⟩⟩, ⟨.polynomial 26,[90, 53, 84, 58, 30],⟨areaIndex (5,6,7),true,(134357/1000000)⟩⟩,
    ⟨.polynomial 27,[109, 69, 104, 90, 27],⟨areaIndex (0,5,7),true,(98977/1000000)⟩⟩, ⟨.polynomial 28,[110, 67, 105, 88, 28],⟨areaIndex (0,1,7),true,(98977/1000000)⟩⟩,
    ⟨.polynomial 29,[99, 60, 91, 74, 40],⟨areaIndex (2,7,8),true,(343693/1000000)⟩⟩, ⟨.polynomial 30,[89, 61, 0, 10, 44],⟨areaIndex (1,7,8),true,(55867/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(55867/500000)⟩, ⟨areaIndex (2,7,8),true,(343693/1000000)⟩, ⟨areaIndex (0,1,7),true,(98977/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(98977/1000000)⟩, ⟨areaIndex (5,6,7),true,(134357/1000000)⟩, ⟨areaIndex (3,6,7),true,(93359/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(6863/50000)⟩, ⟨areaIndex (3,6,8),true,(27183/250000)⟩, ⟨areaIndex (0,1,6),true,(6863/50000)⟩,
    ⟨areaIndex (0,5,6),true,(6863/50000)⟩, ⟨areaIndex (0,4,6),true,(73589/500000)⟩, ⟨areaIndex (5,1,8),true,(51799/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 31,[90, 57, 19, 59, 40],⟨areaIndex (2,8,9),true,(110659/1000000)⟩⟩, ⟨.polynomial 32,[110, 66, 105, 84, 28],⟨areaIndex (0,4,9),true,(29567/125000)⟩⟩,
    ⟨.polynomial 33,[111, 58, 106, 18, 29],⟨areaIndex (0,7,9),true,(30451/125000)⟩⟩, ⟨.polynomial 34,[1, 64, 107, 74, 29],⟨areaIndex (0,5,9),true,(327803/1000000)⟩⟩,
    ⟨.polynomial 35,[2, 63, 108, 73, 30],⟨areaIndex (0,1,9),true,(327803/1000000)⟩⟩, ⟨.polynomial 36,[105, 76, 27, 88, 30],⟨areaIndex (2,4,9),true,(133677/1000000)⟩⟩,
    ⟨.polynomial 37,[0, 62, 5, 72, 32],⟨areaIndex (2,7,9),true,(971/6250)⟩⟩, ⟨.polynomial 38,[32, 33, 90, 68, 82],⟨areaIndex (4,5,9),false,(108013/200000)⟩⟩,
    ⟨.polynomial 39,[32, 34, 91, 67, 83],⟨areaIndex (4,1,9),false,(294319/500000)⟩⟩, ⟨.polynomial 40,[92, 66, 86, 74, 36],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 41,[93, 66, 85, 76, 36],⟨areaIndex (3,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 42,[88, 67, 0, 68, 38],⟨areaIndex (6,7,9),true,(67167/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(67167/500000)⟩, ⟨areaIndex (3,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,6,9),true,(29567/250000)⟩,
    ⟨areaIndex (4,1,9),false,(294319/500000)⟩, ⟨areaIndex (4,5,9),false,(108013/200000)⟩, ⟨areaIndex (2,7,9),true,(971/6250)⟩,
    ⟨areaIndex (2,4,9),true,(133677/1000000)⟩, ⟨areaIndex (0,1,9),true,(327803/1000000)⟩, ⟨areaIndex (0,5,9),true,(327803/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(30451/125000)⟩, ⟨areaIndex (0,4,9),true,(29567/125000)⟩, ⟨areaIndex (2,8,9),true,(110659/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 43,[83, 69, 2, 73, 38],⟨areaIndex (5,6,9),true,(126301/500000)⟩⟩, ⟨.polynomial 44,[82, 70, 3, 72, 39],⟨areaIndex (1,6,9),true,(126301/500000)⟩⟩,
    ⟨.polynomial 45,[128, 24, 34],⟨areaIndex (0,2,4),true,(17161/50000)⟩⟩, ⟨.polynomial 46,[129, 121, 34],⟨areaIndex (0,2,8),true,(62679/200000)⟩⟩,
    ⟨.polynomial 47,[126, 25, 98],⟨areaIndex (0,3,5),true,(16163/50000)⟩⟩, ⟨.polynomial 48,[127, 25, 96],⟨areaIndex (0,3,1),true,(16163/50000)⟩⟩,
    ⟨.polynomial 49,[128, 24, 23],⟨areaIndex (0,3,7),true,(323619/1000000)⟩⟩, ⟨.polynomial 50,[127, 22, 92],⟨areaIndex (0,4,5),true,(284977/1000000)⟩⟩,
    ⟨.polynomial 51,[128, 22, 90],⟨areaIndex (0,4,1),true,(284977/1000000)⟩⟩, ⟨.polynomial 52,[17, 125, 82],⟨areaIndex (0,5,8),true,(513803/1000000)⟩⟩,
    ⟨.polynomial 53,[17, 126, 81],⟨areaIndex (0,1,8),true,(513803/1000000)⟩⟩, ⟨.polynomial 54,[20, 127, 79],⟨areaIndex (0,7,8),true,(53701/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(53701/125000)⟩, ⟨areaIndex (0,1,8),true,(513803/1000000)⟩, ⟨areaIndex (0,5,8),true,(513803/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(284977/1000000)⟩, ⟨areaIndex (0,4,5),true,(284977/1000000)⟩, ⟨areaIndex (0,3,7),true,(323619/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(16163/50000)⟩, ⟨areaIndex (0,3,5),true,(16163/50000)⟩, ⟨areaIndex (0,2,8),true,(62679/200000)⟩,
    ⟨areaIndex (0,2,4),true,(17161/50000)⟩, ⟨areaIndex (1,6,9),true,(126301/500000)⟩, ⟨areaIndex (5,6,9),true,(126301/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 55,[72, 39, 97],⟨areaIndex (2,5,7),false,(341527/500000)⟩⟩, ⟨.polynomial 56,[120, 114, 29],⟨areaIndex (2,5,7),true,(320357/1000000)⟩⟩,
    ⟨.polynomial 57,[121, 71, 45],⟨areaIndex (5,6,8),false,(135181/200000)⟩⟩, ⟨.polynomial 58,[71, 26, 86],⟨areaIndex (2,1,9),false,(361763/500000)⟩⟩,
    ⟨.polynomial 59,[21, 27, 84],⟨areaIndex (2,7,8),true,(359019/1000000)⟩⟩, ⟨.polynomial 60,[18, 104, 85],⟨areaIndex (3,7,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 61,[22, 56, 91],⟨areaIndex (4,5,8),false,(296663/500000)⟩⟩, ⟨.polynomial 62,[22, 57, 90],⟨areaIndex (4,1,8),false,(641899/1000000)⟩⟩,
    ⟨.polynomial 63,[19, 93, 89],⟨areaIndex (5,6,8),true,(219301/500000)⟩⟩, ⟨.polynomial 64,[19, 92, 90],⟨areaIndex (1,6,8),true,(219301/500000)⟩⟩,
    ⟨.polynomial 65,[22, 91, 90],⟨areaIndex (6,7,8),true,(160167/500000)⟩⟩, ⟨.polynomial 66,[78],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(411739/1000000)⟩, ⟨areaIndex (6,7,8),true,(160167/500000)⟩, ⟨areaIndex (1,6,8),true,(219301/500000)⟩,
    ⟨areaIndex (5,6,8),true,(219301/500000)⟩, ⟨areaIndex (4,1,8),false,(641899/1000000)⟩, ⟨areaIndex (4,5,8),false,(296663/500000)⟩,
    ⟨areaIndex (3,7,8),true,(76067/250000)⟩, ⟨areaIndex (2,7,8),true,(359019/1000000)⟩, ⟨areaIndex (2,1,9),false,(361763/500000)⟩,
    ⟨areaIndex (5,6,8),false,(135181/200000)⟩, ⟨areaIndex (2,5,7),true,(320357/1000000)⟩, ⟨areaIndex (2,5,7),false,(341527/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 67,[63],⟨areaIndex (0,3,9),true,(302739/1000000)⟩⟩, ⟨.polynomial 68,[63],⟨areaIndex (4,5,9),true,(302739/1000000)⟩⟩,
    ⟨.polynomial 69,[64],⟨areaIndex (4,1,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[22, 19, 17, 78, 77, 76, 75],⟨areaIndex (0,5,9),true,(5591/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[22, 19, 17, 79, 78, 77, 76],⟨areaIndex (0,1,9),true,(5591/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[22, 149, 17, 80, 79, 78, 77],⟨areaIndex (0,7,9),true,(123849/500000)⟩⟩,
    ⟨.polynomial 70,[5, 146],⟨areaIndex (0,4,9),true,(237443/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[146, 142, 136, 82, 81, 80, 79],⟨areaIndex (2,5,9),true,(505363/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[146, 64, 63, 83, 82, 81, 80],⟨areaIndex (2,6,9),true,(105119/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[62, 60, 16, 84, 83, 82, 81],⟨areaIndex (2,7,9),true,(192651/1000000)⟩⟩,
    ⟨.polynomial 71,[8, 107],⟨areaIndex (3,5,9),true,(237443/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[52, 115, 12, 86, 85, 84, 83],⟨areaIndex (6,7,9),true,(77549/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(77549/500000)⟩, ⟨areaIndex (3,5,9),true,(237443/1000000)⟩, ⟨areaIndex (2,7,9),true,(192651/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(105119/1000000)⟩, ⟨areaIndex (2,5,9),true,(505363/1000000)⟩, ⟨areaIndex (0,4,9),true,(237443/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(123849/500000)⟩, ⟨areaIndex (0,1,9),true,(5591/15625)⟩, ⟨areaIndex (0,5,9),true,(5591/15625)⟩,
    ⟨areaIndex (4,1,9),true,(302739/1000000)⟩, ⟨areaIndex (4,5,9),true,(302739/1000000)⟩, ⟨areaIndex (0,3,9),true,(302739/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 72,[162, 153, 3],⟨areaIndex (0,2,9),true,(291119/1000000)⟩⟩, ⟨.polynomial 73,[6, 153, 114],⟨areaIndex (0,4,8),true,(423443/1000000)⟩⟩,
    ⟨.polynomial 74,[10, 154, 111],⟨areaIndex (0,5,8),true,(33989/62500)⟩⟩, ⟨.polynomial 75,[10, 155, 110],⟨areaIndex (0,1,8),true,(33989/62500)⟩⟩,
    ⟨.polynomial 76,[10, 156, 108],⟨areaIndex (0,7,8),true,(216849/500000)⟩⟩, ⟨.polynomial 77,[98, 148, 20],⟨areaIndex (2,6,8),false,(182349/500000)⟩⟩,
    ⟨.polynomial 5,[10, 53, 115],⟨areaIndex (2,5,8),true,(354511/500000)⟩⟩, ⟨.polynomial 78,[9, 54, 111],⟨areaIndex (2,7,8),true,(39631/100000)⟩⟩,
    ⟨.polynomial 7,[9, 131, 117],⟨areaIndex (3,5,8),true,(423443/1000000)⟩⟩, ⟨.polynomial 79,[9, 114, 113],⟨areaIndex (6,7,8),true,(170549/500000)⟩⟩,
    ⟨.polynomial 80,[22, 164, 168, 8, 109],⟨areaIndex (0,4,6),true,(88657/500000)⟩⟩, ⟨.polynomial 81,[169, 6, 40, 165, 110],⟨areaIndex (0,6,7),true,(160783/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(160783/1000000)⟩, ⟨areaIndex (0,4,6),true,(88657/500000)⟩, ⟨areaIndex (6,7,8),true,(170549/500000)⟩,
    ⟨areaIndex (3,5,8),true,(423443/1000000)⟩, ⟨areaIndex (2,7,8),true,(39631/100000)⟩, ⟨areaIndex (2,5,8),true,(354511/500000)⟩,
    ⟨areaIndex (2,6,8),false,(182349/500000)⟩, ⟨areaIndex (0,7,8),true,(216849/500000)⟩, ⟨areaIndex (0,1,8),true,(33989/62500)⟩,
    ⟨areaIndex (0,5,8),true,(33989/62500)⟩, ⟨areaIndex (0,4,8),true,(423443/1000000)⟩, ⟨areaIndex (0,2,9),true,(291119/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 82,[175, 16, 11, 73, 32],⟨areaIndex (0,2,5),true,(104087/1000000)⟩⟩, ⟨.polynomial 11,[160, 150, 76, 156, 36],⟨areaIndex (2,4,6),true,(55431/500000)⟩⟩,
    ⟨.polynomial 12,[157, 6, 7, 151, 37],⟨areaIndex (2,6,8),true,(75247/500000)⟩⟩, ⟨.polynomial 14,[166, 33, 164, 75, 105],⟨areaIndex (2,3,7),true,(162539/1000000)⟩⟩,
    ⟨.polynomial 16,[49, 137, 172, 163, 114],⟨areaIndex (2,4,7),true,(63713/500000)⟩⟩, ⟨.polynomial 18,[4, 139, 172, 164, 115],⟨areaIndex (2,5,1),true,(1532/15625)⟩⟩,
    ⟨.polynomial 83,[46, 128, 15, 139, 35],⟨areaIndex (0,5,7),true,(129909/1000000)⟩⟩, ⟨.polynomial 19,[170, 129, 41, 10, 112],⟨areaIndex (3,5,7),true,(22537/125000)⟩⟩,
    ⟨.polynomial 84,[47, 68, 16, 138, 36],⟨areaIndex (0,1,7),true,(25679/200000)⟩⟩, ⟨.polynomial 22,[179, 36, 175, 151, 102],⟨areaIndex (0,5,6),true,(3923/20000)⟩⟩,
    ⟨.polynomial 23,[180, 36, 176, 149, 103],⟨areaIndex (0,1,6),true,(3923/20000)⟩⟩, ⟨.polynomial 23,[181, 37, 177, 150, 105],⟨areaIndex (3,6,8),true,(77691/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(77691/500000)⟩, ⟨areaIndex (0,1,6),true,(3923/20000)⟩, ⟨areaIndex (0,5,6),true,(3923/20000)⟩,
    ⟨areaIndex (0,1,7),true,(25679/200000)⟩, ⟨areaIndex (3,5,7),true,(22537/125000)⟩, ⟨areaIndex (0,5,7),true,(129909/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(1532/15625)⟩, ⟨areaIndex (2,4,7),true,(63713/500000)⟩, ⟨areaIndex (2,3,7),true,(162539/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(75247/500000)⟩, ⟨areaIndex (2,4,6),true,(55431/500000)⟩, ⟨areaIndex (0,2,5),true,(104087/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 85,[182, 58, 177, 151, 106],⟨areaIndex (3,6,9),true,(12627/125000)⟩⟩, ⟨.polynomial 25,[175, 15, 162, 1, 19],⟨areaIndex (3,6,7),true,(25321/200000)⟩⟩,
    ⟨.polynomial 26,[169, 16, 163, 41, 20],⟨areaIndex (5,6,7),true,(198827/1000000)⟩⟩, ⟨.polynomial 86,[167, 17, 164, 41, 21],⟨areaIndex (1,6,7),true,(198827/1000000)⟩⟩,
    ⟨.polynomial 87,[21, 133, 13, 137, 49],⟨areaIndex (2,8,9),true,(118263/1000000)⟩⟩, ⟨.polynomial 88,[40, 39, 37, 160, 102],⟨areaIndex (0,4,9),true,(62071/200000)⟩⟩,
    ⟨.polynomial 33,[41, 134, 182, 67, 105],⟨areaIndex (0,7,9),true,(267697/1000000)⟩⟩, ⟨.polynomial 34,[1, 140, 183, 41, 105],⟨areaIndex (0,5,9),true,(77967/200000)⟩⟩,
    ⟨.polynomial 35,[2, 139, 184, 41, 106],⟨areaIndex (0,1,9),true,(77967/200000)⟩⟩, ⟨.polynomial 36,[181, 43, 37, 164, 106],⟨areaIndex (2,4,9),true,(1867/10000)⟩⟩,
    ⟨.polynomial 37,[0, 138, 5, 148, 108],⟨areaIndex (2,7,9),true,(19391/100000)⟩⟩, ⟨.polynomial 89,[166, 70, 10, 45, 108],⟨areaIndex (4,6,9),true,(33583/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(33583/250000)⟩, ⟨areaIndex (2,7,9),true,(19391/100000)⟩, ⟨areaIndex (2,4,9),true,(1867/10000)⟩,
    ⟨areaIndex (0,1,9),true,(77967/200000)⟩, ⟨areaIndex (0,5,9),true,(77967/200000)⟩, ⟨areaIndex (0,7,9),true,(267697/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(62071/200000)⟩, ⟨areaIndex (2,8,9),true,(118263/1000000)⟩, ⟨areaIndex (1,6,7),true,(198827/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(198827/1000000)⟩, ⟨areaIndex (3,6,7),true,(25321/200000)⟩, ⟨areaIndex (3,6,9),true,(12627/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 38,[167, 145, 159, 46, 110],⟨areaIndex (3,5,9),true,(25163/100000)⟩⟩, ⟨.polynomial 39,[168, 144, 160, 46, 111],⟨areaIndex (3,1,9),true,(25163/100000)⟩⟩,
    ⟨.polynomial 43,[48, 143, 2, 147, 112],⟨areaIndex (5,6,9),true,(277911/1000000)⟩⟩, ⟨.polynomial 44,[48, 144, 3, 146, 113],⟨areaIndex (1,6,9),true,(277911/1000000)⟩⟩,
    ⟨.polynomial 45,[202, 29, 26],⟨areaIndex (0,2,4),true,(47647/125000)⟩⟩, ⟨.polynomial 90,[143, 203, 18],⟨areaIndex (2,1,6),true,(96941/1000000)⟩⟩,
    ⟨.polynomial 91,[144, 74, 134],⟨areaIndex (0,1,8),false,(402999/500000)⟩⟩, ⟨.polynomial 92,[205, 31, 180],⟨areaIndex (0,2,7),true,(346783/1000000)⟩⟩,
    ⟨.polynomial 46,[206, 198, 29],⟨areaIndex (0,2,8),true,(168247/500000)⟩⟩, ⟨.polynomial 93,[56, 15, 121],⟨areaIndex (0,3,4),true,(466833/1000000)⟩⟩,
    ⟨.polynomial 47,[204, 24, 176],⟨areaIndex (0,3,5),true,(7643/20000)⟩⟩, ⟨.polynomial 48,[205, 24, 174],⟨areaIndex (0,3,1),true,(7643/20000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(7643/20000)⟩, ⟨areaIndex (0,3,5),true,(7643/20000)⟩, ⟨areaIndex (0,3,4),true,(466833/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(168247/500000)⟩, ⟨areaIndex (0,2,7),true,(346783/1000000)⟩, ⟨areaIndex (0,1,8),false,(402999/500000)⟩,
    ⟨areaIndex (2,1,6),true,(96941/1000000)⟩, ⟨areaIndex (0,2,4),true,(47647/125000)⟩, ⟨areaIndex (1,6,9),true,(277911/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(277911/1000000)⟩, ⟨areaIndex (3,1,9),true,(25163/100000)⟩, ⟨areaIndex (3,5,9),true,(25163/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 49,[206, 36, 22],⟨areaIndex (0,3,7),true,(95097/250000)⟩⟩, ⟨.polynomial 94,[207, 203, 25],⟨areaIndex (0,3,8),true,(170691/500000)⟩⟩,
    ⟨.polynomial 50,[206, 31, 171],⟨areaIndex (0,4,5),true,(315909/1000000)⟩⟩, ⟨.polynomial 51,[207, 30, 169],⟨areaIndex (0,4,1),true,(62879/200000)⟩⟩,
    ⟨.polynomial 95,[22, 204, 165],⟨areaIndex (0,4,8),true,(99271/200000)⟩⟩, ⟨.polynomial 52,[21, 205, 162],⟨areaIndex (0,5,8),true,(115167/200000)⟩⟩,
    ⟨.polynomial 53,[21, 206, 161],⟨areaIndex (0,1,8),true,(115167/200000)⟩⟩, ⟨.polynomial 53,[12, 207, 162],⟨areaIndex (0,1,9),false,(309999/500000)⟩⟩,
    ⟨.polynomial 54,[25, 208, 160],⟨areaIndex (0,7,8),true,(453697/1000000)⟩⟩, ⟨.polynomial 55,[153, 40, 178],⟨areaIndex (2,5,7),false,(337937/500000)⟩⟩,
    ⟨.polynomial 56,[201, 195, 31],⟨areaIndex (2,5,7),true,(384827/1000000)⟩⟩, ⟨.polynomial 57,[202, 152, 44],⟨areaIndex (5,6,8),false,(326403/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,8),false,(326403/500000)⟩, ⟨areaIndex (2,5,7),true,(384827/1000000)⟩, ⟨areaIndex (2,5,7),false,(337937/500000)⟩,
    ⟨areaIndex (0,7,8),true,(453697/1000000)⟩, ⟨areaIndex (0,1,9),false,(309999/500000)⟩, ⟨areaIndex (0,1,8),true,(115167/200000)⟩,
    ⟨areaIndex (0,5,8),true,(115167/200000)⟩, ⟨areaIndex (0,4,8),true,(99271/200000)⟩, ⟨areaIndex (0,4,1),true,(62879/200000)⟩,
    ⟨areaIndex (0,4,5),true,(315909/1000000)⟩, ⟨areaIndex (0,3,8),true,(170691/500000)⟩, ⟨areaIndex (0,3,7),true,(95097/250000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 96,[64, 31, 169],⟨areaIndex (2,5,8),true,(358313/500000)⟩⟩, ⟨.polynomial 97,[19, 198, 33],⟨areaIndex (2,1,7),true,(12149/31250)⟩⟩,
    ⟨.polynomial 59,[27, 33, 166],⟨areaIndex (2,7,8),true,(405173/1000000)⟩⟩, ⟨.polynomial 98,[26, 186, 172],⟨areaIndex (3,5,8),true,(43763/100000)⟩⟩,
    ⟨.polynomial 99,[26, 187, 171],⟨areaIndex (3,1,8),true,(43763/100000)⟩⟩, ⟨.polynomial 63,[26, 174, 170],⟨areaIndex (5,6,8),true,(463911/1000000)⟩⟩,
    ⟨.polynomial 64,[26, 173, 171],⟨areaIndex (1,6,8),true,(463911/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[20, 16, 13, 154, 153, 152, 151],⟨areaIndex (0,5,9),true,(404863/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[20, 16, 13, 155, 154, 153, 152],⟨areaIndex (0,1,9),true,(16167/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[20, 225, 12, 156, 155, 154, 153],⟨areaIndex (0,7,9),true,(1079/4000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[221, 217, 9, 157, 156, 155, 154],⟨areaIndex (2,5,9),true,(255767/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[55, 54, 8, 158, 157, 156, 155],⟨areaIndex (2,7,9),true,(212751/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(212751/1000000)⟩, ⟨areaIndex (2,5,9),true,(255767/500000)⟩, ⟨areaIndex (0,7,9),true,(1079/4000)⟩,
    ⟨areaIndex (0,1,9),true,(16167/40000)⟩, ⟨areaIndex (0,5,9),true,(404863/1000000)⟩, ⟨areaIndex (1,6,8),true,(463911/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(463911/1000000)⟩, ⟨areaIndex (3,1,8),true,(43763/100000)⟩, ⟨areaIndex (3,5,8),true,(43763/100000)⟩,
    ⟨areaIndex (2,7,8),true,(405173/1000000)⟩, ⟨areaIndex (2,1,7),true,(12149/31250)⟩, ⟨areaIndex (2,5,8),true,(358313/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[46, 188, 62, 159, 158, 157, 156],⟨areaIndex (6,7,9),true,(42457/250000)⟩⟩, ⟨.polynomial 74,[5, 225, 182],⟨areaIndex (0,5,8),true,(590863/1000000)⟩⟩,
    ⟨.polynomial 75,[5, 226, 181],⟨areaIndex (0,1,8),true,(23607/40000)⟩⟩, ⟨.polynomial 76,[5, 227, 179],⟨areaIndex (0,7,8),true,(1823/4000)⟩⟩,
    ⟨.polynomial 4,[172, 17, 197],⟨areaIndex (2,4,7),false,(418473/1000000)⟩⟩, ⟨.polynomial 77,[170, 220, 11],⟨areaIndex (2,6,8),false,(339389/1000000)⟩⟩,
    ⟨.polynomial 5,[7, 49, 187],⟨areaIndex (2,5,8),true,(722797/1000000)⟩⟩, ⟨.polynomial 78,[7, 50, 183],⟨areaIndex (2,7,8),true,(212007/500000)⟩⟩,
    ⟨.polynomial 79,[7, 185, 184],⟨areaIndex (6,7,8),true,(88957/250000)⟩⟩, ⟨.polynomial 80,[35, 235, 239, 28, 180],⟨areaIndex (0,4,6),true,(204491/1000000)⟩⟩,
    ⟨.polynomial 100,[35, 236, 240, 8, 181],⟨areaIndex (0,5,6),true,(206577/1000000)⟩⟩, ⟨.polynomial 101,[35, 237, 241, 8, 182],⟨areaIndex (0,1,6),true,(206431/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(206431/1000000)⟩, ⟨areaIndex (0,5,6),true,(206577/1000000)⟩, ⟨areaIndex (0,4,6),true,(204491/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(88957/250000)⟩, ⟨areaIndex (2,7,8),true,(212007/500000)⟩, ⟨areaIndex (2,5,8),true,(722797/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(339389/1000000)⟩, ⟨areaIndex (2,4,7),false,(418473/1000000)⟩, ⟨areaIndex (0,7,8),true,(1823/4000)⟩,
    ⟨areaIndex (0,1,8),true,(23607/40000)⟩, ⟨areaIndex (0,5,8),true,(590863/1000000)⟩, ⟨areaIndex (6,7,9),true,(42457/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 10,[247, 5, 39, 66, 176],⟨areaIndex (0,2,5),true,(54041/500000)⟩⟩, ⟨.polynomial 11,[232, 222, 68, 228, 27],⟨areaIndex (2,4,6),true,(113027/1000000)⟩⟩,
    ⟨.polynomial 12,[229, 6, 7, 223, 28],⟨areaIndex (2,6,8),true,(789/5000)⟩⟩, ⟨.polynomial 14,[238, 105, 236, 67, 177],⟨areaIndex (2,3,7),true,(172731/1000000)⟩⟩,
    ⟨.polynomial 16,[47, 209, 244, 235, 186],⟨areaIndex (2,4,7),true,(132089/1000000)⟩⟩, ⟨.polynomial 102,[245, 209, 36, 210, 187],⟨areaIndex (4,7,8),true,(19051/200000)⟩⟩,
    ⟨.polynomial 18,[5, 212, 245, 237, 188],⟨areaIndex (2,5,1),true,(49269/500000)⟩⟩, ⟨.polynomial 20,[0, 201, 12, 203, 33],⟨areaIndex (5,1,8),true,(22603/200000)⟩⟩,
    ⟨.polynomial 103,[44, 0, 247, 27, 49],⟨areaIndex (3,5,1),true,(1301/12500)⟩⟩, ⟨.polynomial 23,[251, 26, 247, 220, 175],⟨areaIndex (3,6,8),true,(8139/50000)⟩⟩,
    ⟨.polynomial 85,[252, 54, 247, 221, 176],⟨areaIndex (3,6,9),true,(54207/500000)⟩⟩, ⟨.polynomial 24,[253, 14, 249, 69, 176],⟨areaIndex (0,6,7),true,(22251/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(22251/125000)⟩, ⟨areaIndex (3,6,9),true,(54207/500000)⟩, ⟨areaIndex (3,6,8),true,(8139/50000)⟩,
    ⟨areaIndex (3,5,1),true,(1301/12500)⟩, ⟨areaIndex (5,1,8),true,(22603/200000)⟩, ⟨areaIndex (2,5,1),true,(49269/500000)⟩,
    ⟨areaIndex (4,7,8),true,(19051/200000)⟩, ⟨areaIndex (2,4,7),true,(132089/1000000)⟩, ⟨areaIndex (2,3,7),true,(172731/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(789/5000)⟩, ⟨areaIndex (2,4,6),true,(113027/1000000)⟩, ⟨areaIndex (0,2,5),true,(54041/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 25,[246, 15, 233, 2, 18],⟨areaIndex (3,6,7),true,(142109/1000000)⟩⟩, ⟨.polynomial 26,[240, 16, 234, 31, 19],⟨areaIndex (5,6,7),true,(112313/500000)⟩⟩,
    ⟨.polynomial 86,[56, 17, 235, 31, 20],⟨areaIndex (1,6,7),true,(114379/500000)⟩⟩, ⟨.polynomial 27,[55, 220, 255, 40, 22],⟨areaIndex (0,5,7),true,(16259/100000)⟩⟩,
    ⟨.polynomial 28,[56, 218, 256, 38, 23],⟨areaIndex (0,1,7),true,(81733/500000)⟩⟩, ⟨.polynomial 104,[26, 211, 25, 9, 198],⟨areaIndex (1,7,8),true,(12999/100000)⟩⟩,
    ⟨.polynomial 87,[23, 207, 15, 211, 42],⟨areaIndex (2,8,9),true,(125451/1000000)⟩⟩, ⟨.polynomial 88,[114, 113, 35, 234, 176],⟨areaIndex (0,4,9),true,(160611/500000)⟩⟩,
    ⟨.polynomial 35,[0, 211, 256, 113, 48],⟨areaIndex (4,8,9),true,(46797/500000)⟩⟩, ⟨.polynomial 89,[236, 66, 10, 115, 178],⟨areaIndex (4,6,9),true,(145743/1000000)⟩⟩,
    ⟨.polynomial 43,[116, 211, 0, 215, 180],⟨areaIndex (5,6,9),true,(285167/1000000)⟩⟩, ⟨.polynomial 44,[116, 212, 1, 214, 181],⟨areaIndex (1,6,9),true,(285167/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(285167/1000000)⟩, ⟨areaIndex (5,6,9),true,(285167/1000000)⟩, ⟨areaIndex (4,6,9),true,(145743/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(46797/500000)⟩, ⟨areaIndex (0,4,9),true,(160611/500000)⟩, ⟨areaIndex (2,8,9),true,(125451/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(12999/100000)⟩, ⟨areaIndex (0,1,7),true,(81733/500000)⟩, ⟨areaIndex (0,5,7),true,(16259/100000)⟩,
    ⟨areaIndex (1,6,7),true,(114379/500000)⟩, ⟨areaIndex (5,6,7),true,(112313/500000)⟩, ⟨areaIndex (3,6,7),true,(142109/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 45,[270, 26, 22],⟨areaIndex (0,2,4),true,(205259/500000)⟩⟩, ⟨.polynomial 90,[211, 271, 25],⟨areaIndex (2,1,6),true,(53611/500000)⟩⟩,
    ⟨.polynomial 92,[272, 14, 247],⟨areaIndex (0,2,7),true,(45501/125000)⟩⟩, ⟨.polynomial 46,[273, 265, 24],⟨areaIndex (0,2,8),true,(1719/5000)⟩⟩,
    ⟨.polynomial 105,[62, 59, 203],⟨areaIndex (0,3,4),true,(126369/250000)⟩⟩, ⟨.polynomial 47,[271, 30, 243],⟨areaIndex (0,3,5),true,(392577/1000000)⟩⟩,
    ⟨.polynomial 48,[272, 30, 241],⟨areaIndex (0,3,1),true,(392431/1000000)⟩⟩, ⟨.polynomial 106,[215, 65, 204],⟨areaIndex (0,1,8),false,(782211/1000000)⟩⟩,
    ⟨.polynomial 49,[274, 20, 19],⟨areaIndex (0,3,7),true,(413117/1000000)⟩⟩, ⟨.polynomial 94,[275, 271, 23],⟨areaIndex (0,3,8),true,(17439/50000)⟩⟩,
    ⟨.polynomial 50,[274, 18, 239],⟨areaIndex (0,4,5),true,(34859/100000)⟩⟩, ⟨.polynomial 51,[275, 18, 237],⟨areaIndex (0,4,1),true,(174733/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(174733/500000)⟩, ⟨areaIndex (0,4,5),true,(34859/100000)⟩, ⟨areaIndex (0,3,8),true,(17439/50000)⟩,
    ⟨areaIndex (0,3,7),true,(413117/1000000)⟩, ⟨areaIndex (0,1,8),false,(782211/1000000)⟩, ⟨areaIndex (0,3,1),true,(392431/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(392577/1000000)⟩, ⟨areaIndex (0,3,4),true,(126369/250000)⟩, ⟨areaIndex (0,2,8),true,(1719/5000)⟩,
    ⟨areaIndex (0,2,7),true,(45501/125000)⟩, ⟨areaIndex (2,1,6),true,(53611/500000)⟩, ⟨areaIndex (0,2,4),true,(205259/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 95,[16, 272, 15],⟨areaIndex (0,4,8),true,(63477/125000)⟩⟩, ⟨.polynomial 107,[271, 11, 248],⟨areaIndex (2,3,1),true,(146611/500000)⟩⟩,
    ⟨.polynomial 55,[218, 33, 243],⟨areaIndex (2,5,7),false,(671211/1000000)⟩⟩, ⟨.polynomial 56,[266, 260, 25],⟨areaIndex (2,5,7),true,(205313/500000)⟩⟩,
    ⟨.polynomial 57,[267, 217, 37],⟨areaIndex (5,6,8),false,(1291/2000)⟩⟩, ⟨.polynomial 96,[54, 22, 234],⟨areaIndex (2,5,8),true,(145997/200000)⟩⟩,
    ⟨.polynomial 97,[16, 263, 27],⟨areaIndex (2,1,7),true,(21449/50000)⟩⟩, ⟨.polynomial 59,[55, 24, 231],⟨areaIndex (2,7,8),true,(215601/500000)⟩⟩,
    ⟨.polynomial 108,[219, 259, 23],⟨areaIndex (3,8,9),false,(145667/1000000)⟩⟩, ⟨.polynomial 109,[250, 39, 239],⟨areaIndex (4,5,8),true,(56251/200000)⟩⟩,
    ⟨.polynomial 110,[248, 40, 28],⟨areaIndex (4,1,8),true,(63649/200000)⟩⟩, ⟨.polynomial 110,[249, 147, 41],⟨areaIndex (1,7,8),false,(113411/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(113411/250000)⟩, ⟨areaIndex (4,1,8),true,(63649/200000)⟩, ⟨areaIndex (4,5,8),true,(56251/200000)⟩,
    ⟨areaIndex (3,8,9),false,(145667/1000000)⟩, ⟨areaIndex (2,7,8),true,(215601/500000)⟩, ⟨areaIndex (2,1,7),true,(21449/50000)⟩,
    ⟨areaIndex (2,5,8),true,(145997/200000)⟩, ⟨areaIndex (5,6,8),false,(1291/2000)⟩, ⟨areaIndex (2,5,7),true,(205313/500000)⟩,
    ⟨areaIndex (2,5,7),false,(671211/1000000)⟩, ⟨areaIndex (2,3,1),true,(146611/500000)⟩, ⟨areaIndex (0,4,8),true,(63477/125000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 63,[25, 241, 237],⟨areaIndex (5,6,8),true,(471167/1000000)⟩⟩, ⟨.polynomial 64,[25, 240, 238],⟨areaIndex (1,6,8),true,(471167/1000000)⟩⟩,
    ⟨.polynomial 67,[5],⟨areaIndex (0,3,9),true,(303333/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[21, 16, 61, 222, 221, 220, 219],⟨areaIndex (0,5,9),true,(21333/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[21, 16, 61, 223, 222, 221, 220],⟨areaIndex (0,1,9),true,(426831/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[20, 293, 61, 224, 223, 222, 221],⟨areaIndex (0,7,9),true,(69809/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[289, 285, 12, 225, 224, 223, 222],⟨areaIndex (2,5,9),true,(515177/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[289, 53, 52, 226, 225, 224, 223],⟨areaIndex (2,6,9),true,(58067/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[52, 51, 12, 227, 226, 225, 224],⟨areaIndex (2,7,9),true,(224749/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[44, 257, 60, 228, 227, 226, 225],⟨areaIndex (6,7,9),true,(178073/1000000)⟩⟩,
    ⟨.polynomial 72,[304, 295, 2],⟨areaIndex (0,2,9),true,(151067/500000)⟩⟩, ⟨.polynomial 74,[7, 295, 252],⟨areaIndex (0,5,8),true,(30633/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30633/50000)⟩, ⟨areaIndex (0,2,9),true,(151067/500000)⟩, ⟨areaIndex (6,7,9),true,(178073/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(224749/1000000)⟩, ⟨areaIndex (2,6,9),true,(58067/500000)⟩, ⟨areaIndex (2,5,9),true,(515177/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(69809/250000)⟩, ⟨areaIndex (0,1,9),true,(426831/1000000)⟩, ⟨areaIndex (0,5,9),true,(21333/50000)⟩,
    ⟨areaIndex (0,3,9),true,(303333/1000000)⟩, ⟨areaIndex (1,6,8),true,(471167/1000000)⟩, ⟨areaIndex (5,6,8),true,(471167/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 75,[7, 296, 251],⟨areaIndex (0,1,8),true,(612831/1000000)⟩⟩, ⟨.polynomial 76,[7, 297, 249],⟨areaIndex (0,7,8),true,(116309/250000)⟩⟩,
    ⟨.polynomial 4,[242, 22, 267],⟨areaIndex (2,4,7),false,(196337/500000)⟩⟩, ⟨.polynomial 77,[240, 290, 14],⟨areaIndex (2,6,8),false,(332133/1000000)⟩⟩,
    ⟨.polynomial 5,[9, 45, 257],⟨areaIndex (2,5,8),true,(183407/250000)⟩⟩, ⟨.polynomial 78,[8, 46, 253],⟨areaIndex (2,7,8),true,(277/625)⟩⟩,
    ⟨.polynomial 79,[8, 255, 254],⟨areaIndex (6,7,8),true,(364073/1000000)⟩⟩, ⟨.polynomial 111,[314, 7, 39, 306, 35],⟨areaIndex (0,2,5),true,(113717/1000000)⟩⟩,
    ⟨.polynomial 80,[39, 306, 310, 31, 251],⟨areaIndex (0,4,6),true,(26891/125000)⟩⟩, ⟨.polynomial 100,[39, 307, 311, 9, 252],⟨areaIndex (0,5,6),true,(106709/500000)⟩⟩,
    ⟨.polynomial 101,[39, 308, 312, 9, 253],⟨areaIndex (0,1,6),true,(13339/62500)⟩⟩, ⟨.polynomial 112,[33, 5, 304, 28, 247],⟨areaIndex (2,3,7),true,(18319/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18319/100000)⟩, ⟨areaIndex (0,1,6),true,(13339/62500)⟩, ⟨areaIndex (0,5,6),true,(106709/500000)⟩,
    ⟨areaIndex (0,4,6),true,(26891/125000)⟩, ⟨areaIndex (0,2,5),true,(113717/1000000)⟩, ⟨areaIndex (6,7,8),true,(364073/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(277/625)⟩, ⟨areaIndex (2,5,8),true,(183407/250000)⟩, ⟨areaIndex (2,6,8),false,(332133/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(196337/500000)⟩, ⟨areaIndex (0,7,8),true,(116309/250000)⟩, ⟨areaIndex (0,1,8),true,(612831/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 11,[303, 293, 67, 299, 33],⟨areaIndex (2,4,6),true,(114459/1000000)⟩⟩, ⟨.polynomial 12,[300, 7, 8, 294, 34],⟨areaIndex (2,6,8),true,(10191/62500)⟩⟩,
    ⟨.polynomial 113,[65, 64, 94, 285, 247],⟨areaIndex (3,5,6),true,(93057/1000000)⟩⟩, ⟨.polynomial 16,[50, 280, 315, 306, 257],⟨areaIndex (2,4,7),true,(67847/500000)⟩⟩,
    ⟨.polynomial 102,[316, 30, 39, 281, 258],⟨areaIndex (4,7,8),true,(4847/50000)⟩⟩, ⟨.polynomial 18,[9, 283, 316, 308, 259],⟨areaIndex (2,5,1),true,(99231/1000000)⟩⟩,
    ⟨.polynomial 20,[0, 272, 13, 274, 39],⟨areaIndex (5,1,8),true,(115397/1000000)⟩⟩, ⟨.polynomial 114,[18, 36, 265, 31, 255],⟨areaIndex (0,1,7),true,(23687/125000)⟩⟩,
    ⟨.polynomial 103,[49, 1, 319, 99, 48],⟨areaIndex (3,5,1),true,(4397/40000)⟩⟩, ⟨.polynomial 115,[323, 7, 319, 315, 246],⟨areaIndex (0,2,6),true,(94479/1000000)⟩⟩,
    ⟨.polynomial 23,[324, 32, 320, 293, 248],⟨areaIndex (3,6,8),true,(164901/1000000)⟩⟩, ⟨.polynomial 85,[325, 59, 320, 294, 249],⟨areaIndex (3,6,9),true,(22107/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(22107/200000)⟩, ⟨areaIndex (3,6,8),true,(164901/1000000)⟩, ⟨areaIndex (0,2,6),true,(94479/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(4397/40000)⟩, ⟨areaIndex (0,1,7),true,(23687/125000)⟩, ⟨areaIndex (5,1,8),true,(115397/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(99231/1000000)⟩, ⟨areaIndex (4,7,8),true,(4847/50000)⟩, ⟨areaIndex (2,4,7),true,(67847/500000)⟩,
    ⟨areaIndex (3,5,6),true,(93057/1000000)⟩, ⟨areaIndex (2,6,8),true,(10191/62500)⟩, ⟨areaIndex (2,4,6),true,(114459/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 24,[326, 17, 322, 71, 249],⟨areaIndex (0,6,7),true,(186771/1000000)⟩⟩, ⟨.polynomial 25,[319, 18, 306, 2, 21],⟨areaIndex (3,6,7),true,(148117/1000000)⟩⟩,
    ⟨.polynomial 26,[313, 19, 307, 37, 22],⟨areaIndex (5,6,7),true,(116937/500000)⟩⟩, ⟨.polynomial 86,[61, 20, 308, 37, 23],⟨areaIndex (1,6,7),true,(249463/1000000)⟩⟩,
    ⟨.polynomial 27,[61, 293, 328, 48, 25],⟨areaIndex (0,5,7),true,(91731/500000)⟩⟩, ⟨.polynomial 116,[55, 280, 325, 108, 57],⟨areaIndex (3,8,9),true,(93499/1000000)⟩⟩,
    ⟨.polynomial 117,[53, 281, 326, 43, 58],⟨areaIndex (4,8,9),true,(98213/1000000)⟩⟩, ⟨.polynomial 104,[30, 285, 29, 12, 272],⟨areaIndex (1,7,8),true,(33807/250000)⟩⟩,
    ⟨.polynomial 87,[27, 281, 18, 285, 51],⟨areaIndex (2,8,9),true,(129189/1000000)⟩⟩, ⟨.polynomial 88,[42, 187, 41, 308, 250],⟨areaIndex (0,4,9),true,(65341/200000)⟩⟩,
    ⟨.polynomial 89,[309, 71, 10, 188, 251],⟨areaIndex (4,6,9),true,(29803/200000)⟩⟩, ⟨.polynomial 38,[310, 288, 5, 189, 253],⟨areaIndex (3,5,9),true,(252663/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(252663/1000000)⟩, ⟨areaIndex (4,6,9),true,(29803/200000)⟩, ⟨areaIndex (0,4,9),true,(65341/200000)⟩,
    ⟨areaIndex (2,8,9),true,(129189/1000000)⟩, ⟨areaIndex (1,7,8),true,(33807/250000)⟩, ⟨areaIndex (4,8,9),true,(98213/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93499/1000000)⟩, ⟨areaIndex (0,5,7),true,(91731/500000)⟩, ⟨areaIndex (1,6,7),true,(249463/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(116937/500000)⟩, ⟨areaIndex (3,6,7),true,(148117/1000000)⟩, ⟨areaIndex (0,6,7),true,(186771/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 39,[252, 254, 311, 287, 6],⟨areaIndex (4,1,9),false,(585497/1000000)⟩⟩, ⟨.polynomial 43,[191, 286, 2, 290, 255],⟨areaIndex (5,6,9),true,(287247/1000000)⟩⟩,
    ⟨.polynomial 44,[191, 287, 3, 289, 256],⟨areaIndex (1,6,9),true,(287247/1000000)⟩⟩, ⟨.polynomial 118,[74, 285, 278],⟨areaIndex (0,4,1),false,(772047/1000000)⟩⟩,
    ⟨.polynomial 45,[18, 31, 27],⟨areaIndex (0,2,4),true,(212033/500000)⟩⟩, ⟨.polynomial 90,[287, 19, 30],⟨areaIndex (2,1,6),true,(57847/500000)⟩⟩,
    ⟨.polynomial 91,[288, 41, 278],⟨areaIndex (0,2,8),false,(253281/500000)⟩⟩, ⟨.polynomial 91,[289, 75, 42],⟨areaIndex (2,1,8),true,(382211/500000)⟩⟩,
    ⟨.polynomial 119,[290, 45, 51],⟨areaIndex (2,1,9),true,(134189/250000)⟩⟩, ⟨.polynomial 92,[23, 20, 326],⟨areaIndex (0,2,7),true,(1497/4000)⟩⟩,
    ⟨.polynomial 46,[24, 344, 32],⟨areaIndex (0,2,8),true,(70107/200000)⟩⟩, ⟨.polynomial 46,[25, 4, 345],⟨areaIndex (2,6,8),false,(319083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(319083/1000000)⟩, ⟨areaIndex (0,2,8),true,(70107/200000)⟩, ⟨areaIndex (0,2,7),true,(1497/4000)⟩,
    ⟨areaIndex (2,1,9),true,(134189/250000)⟩, ⟨areaIndex (2,1,8),true,(382211/500000)⟩, ⟨areaIndex (0,2,8),false,(253281/500000)⟩,
    ⟨areaIndex (2,1,6),true,(57847/500000)⟩, ⟨areaIndex (0,2,4),true,(212033/500000)⟩, ⟨areaIndex (0,4,1),false,(772047/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(287247/1000000)⟩, ⟨areaIndex (5,6,9),true,(287247/1000000)⟩, ⟨areaIndex (4,1,9),false,(585497/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 105,[74, 71, 283],⟨areaIndex (0,3,4),true,(104867/200000)⟩⟩, ⟨.polynomial 47,[351, 39, 34],⟨areaIndex (0,3,5),true,(15979/40000)⟩⟩,
    ⟨.polynomial 48,[352, 39, 321],⟨areaIndex (0,3,1),true,(6241/15625)⟩⟩, ⟨.polynomial 106,[295, 77, 284],⟨areaIndex (0,1,8),false,(774813/1000000)⟩⟩,
    ⟨.polynomial 106,[296, 78, 51],⟨areaIndex (3,1,8),true,(114359/250000)⟩⟩, ⟨.polynomial 49,[355, 28, 27],⟨areaIndex (0,3,7),true,(26743/62500)⟩⟩,
    ⟨.polynomial 94,[356, 352, 31],⟨areaIndex (0,3,8),true,(350901/1000000)⟩⟩, ⟨.polynomial 50,[355, 26, 320],⟨areaIndex (0,4,5),true,(184731/500000)⟩⟩,
    ⟨.polynomial 51,[356, 36, 318],⟨areaIndex (0,4,1),true,(46937/125000)⟩⟩, ⟨.polynomial 51,[17, 357, 319],⟨areaIndex (0,1,7),false,(586047/1000000)⟩⟩,
    ⟨.polynomial 95,[24, 354, 27],⟨areaIndex (0,4,8),true,(258959/500000)⟩⟩, ⟨.polynomial 120,[353, 346, 44],⟨areaIndex (2,3,5),true,(279057/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(279057/1000000)⟩, ⟨areaIndex (0,4,8),true,(258959/500000)⟩, ⟨areaIndex (0,1,7),false,(586047/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(46937/125000)⟩, ⟨areaIndex (0,4,5),true,(184731/500000)⟩, ⟨areaIndex (0,3,8),true,(350901/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(26743/62500)⟩, ⟨areaIndex (3,1,8),true,(114359/250000)⟩, ⟨areaIndex (0,1,8),false,(774813/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(6241/15625)⟩, ⟨areaIndex (0,3,5),true,(15979/40000)⟩, ⟨areaIndex (0,3,4),true,(104867/200000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 107,[354, 18, 331],⟨areaIndex (2,3,1),true,(150847/500000)⟩⟩, ⟨.polynomial 55,[301, 45, 326],⟨areaIndex (2,5,7),false,(333803/500000)⟩⟩,
    ⟨.polynomial 56,[349, 343, 35],⟨areaIndex (2,5,7),true,(209937/500000)⟩⟩, ⟨.polynomial 96,[68, 30, 316],⟨areaIndex (2,5,8),true,(368683/500000)⟩⟩,
    ⟨.polynomial 97,[22, 345, 36],⟨areaIndex (2,1,7),true,(458157/1000000)⟩⟩, ⟨.polynomial 59,[68, 32, 313],⟨areaIndex (2,7,8),true,(223469/500000)⟩⟩,
    ⟨.polynomial 108,[301, 341, 35],⟨areaIndex (3,8,9),false,(17631/125000)⟩⟩, ⟨.polynomial 108,[302, 342, 37],⟨areaIndex (4,8,9),false,(72881/500000)⟩⟩,
    ⟨.polynomial 98,[32, 38, 321],⟨areaIndex (3,5,8),true,(219581/500000)⟩⟩, ⟨.polynomial 98,[303, 39, 322],⟨areaIndex (3,5,9),false,(80407/200000)⟩⟩,
    ⟨.polynomial 99,[303, 40, 321],⟨areaIndex (3,1,9),false,(10823/25000)⟩⟩, ⟨.polynomial 121,[48, 4, 320],⟨areaIndex (3,6,9),true,(116853/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(116853/1000000)⟩, ⟨areaIndex (3,1,9),false,(10823/25000)⟩, ⟨areaIndex (3,5,9),false,(80407/200000)⟩,
    ⟨areaIndex (3,5,8),true,(219581/500000)⟩, ⟨areaIndex (4,8,9),false,(72881/500000)⟩, ⟨areaIndex (3,8,9),false,(17631/125000)⟩,
    ⟨areaIndex (2,7,8),true,(223469/500000)⟩, ⟨areaIndex (2,1,7),true,(458157/1000000)⟩, ⟨areaIndex (2,5,8),true,(368683/500000)⟩,
    ⟨areaIndex (2,5,7),true,(209937/500000)⟩, ⟨areaIndex (2,5,7),false,(333803/500000)⟩, ⟨areaIndex (2,3,1),true,(150847/500000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 122,[334, 332, 44],⟨areaIndex (4,1,6),true,(435463/1000000)⟩⟩, ⟨.polynomial 110,[335, 56, 41],⟨areaIndex (4,1,8),true,(20323/62500)⟩⟩,
    ⟨.polynomial 62,[37, 6, 325],⟨areaIndex (4,1,8),false,(638259/1000000)⟩⟩, ⟨.polynomial 63,[37, 328, 324],⟨areaIndex (5,6,8),true,(473247/1000000)⟩⟩,
    ⟨.polynomial 64,[37, 327, 325],⟨areaIndex (1,6,8),true,(473247/1000000)⟩⟩, ⟨.polynomial 67,[10],⟨areaIndex (0,3,9),true,(19247/62500)⟩⟩,
    ⟨.polynomial 68,[10],⟨areaIndex (4,5,9),true,(151619/500000)⟩⟩, ⟨.polynomial 69,[11],⟨areaIndex (4,1,9),true,(151619/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[30, 24, 80, 311, 310, 309, 308],⟨areaIndex (0,5,9),true,(221987/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[30, 24, 80, 312, 311, 310, 309],⟨areaIndex (0,1,9),true,(446749/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 382, 80, 313, 312, 311, 310],⟨areaIndex (0,7,9),true,(71463/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[23, 374, 19, 314, 313, 312, 311],⟨areaIndex (2,5,9),true,(16163/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16163/31250)⟩, ⟨areaIndex (0,7,9),true,(71463/250000)⟩, ⟨areaIndex (0,1,9),true,(446749/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(221987/500000)⟩, ⟨areaIndex (4,1,9),true,(151619/500000)⟩, ⟨areaIndex (4,5,9),true,(151619/500000)⟩,
    ⟨areaIndex (0,3,9),true,(19247/62500)⟩, ⟨areaIndex (1,6,8),true,(473247/1000000)⟩, ⟨areaIndex (5,6,8),true,(473247/1000000)⟩,
    ⟨areaIndex (4,1,8),false,(638259/1000000)⟩, ⟨areaIndex (4,1,8),true,(20323/62500)⟩, ⟨areaIndex (4,1,6),true,(435463/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[378, 71, 70, 315, 314, 313, 312],⟨areaIndex (2,6,9),true,(58979/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[73, 69, 19, 316, 315, 314, 313],⟨areaIndex (2,7,9),true,(58383/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[357, 13, 9, 317, 316, 315, 314],⟨areaIndex (1,6,9),true,(145051/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[61, 347, 80, 318, 317, 316, 315],⟨areaIndex (6,7,9),true,(4549/25000)⟩⟩,
    ⟨.polynomial 72,[66, 385, 3],⟨areaIndex (0,2,9),true,(305437/1000000)⟩⟩, ⟨.polynomial 74,[8, 385, 342],⟨areaIndex (0,5,8),true,(314987/500000)⟩⟩,
    ⟨.polynomial 75,[8, 386, 341],⟨areaIndex (0,1,8),true,(632749/1000000)⟩⟩, ⟨.polynomial 76,[8, 387, 339],⟨areaIndex (0,7,8),true,(117963/250000)⟩⟩,
    ⟨.polynomial 4,[332, 29, 357],⟨areaIndex (2,4,7),false,(191713/500000)⟩⟩, ⟨.polynomial 5,[9, 60, 346],⟨areaIndex (2,5,8),true,(147881/200000)⟩⟩,
    ⟨.polynomial 78,[8, 61, 342],⟨areaIndex (2,7,8),true,(455721/1000000)⟩⟩, ⟨.polynomial 123,[20, 357, 78],⟨areaIndex (1,7,8),false,(448319/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(448319/1000000)⟩, ⟨areaIndex (2,7,8),true,(455721/1000000)⟩, ⟨areaIndex (2,5,8),true,(147881/200000)⟩,
    ⟨areaIndex (2,4,7),false,(191713/500000)⟩, ⟨areaIndex (0,7,8),true,(117963/250000)⟩, ⟨areaIndex (0,1,8),true,(632749/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(314987/500000)⟩, ⟨areaIndex (0,2,9),true,(305437/1000000)⟩, ⟨areaIndex (6,7,9),true,(4549/25000)⟩,
    ⟨areaIndex (1,6,9),true,(145051/500000)⟩, ⟨areaIndex (2,7,9),true,(58383/250000)⟩, ⟨areaIndex (2,6,9),true,(58979/500000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 124,[9, 347, 345],⟨areaIndex (1,6,8),true,(238051/500000)⟩⟩, ⟨.polynomial 79,[9, 346, 345],⟨areaIndex (6,7,8),true,(9199/25000)⟩⟩,
    ⟨.polynomial 80,[49, 396, 400, 39, 341],⟨areaIndex (0,4,6),true,(221277/1000000)⟩⟩, ⟨.polynomial 100,[49, 397, 401, 9, 342],⟨areaIndex (0,5,6),true,(218559/1000000)⟩⟩,
    ⟨.polynomial 101,[49, 398, 402, 9, 343],⟨areaIndex (0,1,6),true,(219137/1000000)⟩⟩, ⟨.polynomial 81,[403, 9, 47, 399, 344],⟨areaIndex (0,6,7),true,(191021/1000000)⟩⟩,
    ⟨.polynomial 112,[41, 7, 395, 37, 338],⟨areaIndex (2,3,7),true,(607/3125)⟩⟩, ⟨.polynomial 11,[394, 384, 87, 390, 41],⟨areaIndex (2,4,6),true,(115579/1000000)⟩⟩,
    ⟨.polynomial 12,[391, 9, 10, 385, 42],⟨areaIndex (2,6,8),true,(33297/200000)⟩⟩, ⟨.polynomial 113,[84, 82, 36, 376, 338],⟨areaIndex (3,5,6),true,(119/1250)⟩⟩,
    ⟨.polynomial 16,[65, 371, 406, 397, 348],⟨areaIndex (2,4,7),true,(68679/500000)⟩⟩, ⟨.polynomial 125,[407, 33, 48, 369, 67],⟨areaIndex (4,7,8),true,(101557/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101557/1000000)⟩, ⟨areaIndex (2,4,7),true,(68679/500000)⟩, ⟨areaIndex (3,5,6),true,(119/1250)⟩,
    ⟨areaIndex (2,6,8),true,(33297/200000)⟩, ⟨areaIndex (2,4,6),true,(115579/1000000)⟩, ⟨areaIndex (2,3,7),true,(607/3125)⟩,
    ⟨areaIndex (0,6,7),true,(191021/1000000)⟩, ⟨areaIndex (0,1,6),true,(219137/1000000)⟩, ⟨areaIndex (0,5,6),true,(218559/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(221277/1000000)⟩, ⟨areaIndex (6,7,8),true,(9199/25000)⟩, ⟨areaIndex (1,6,8),true,(238051/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 126,[407, 362, 18, 364, 332],⟨areaIndex (5,1,8),true,(14719/125000)⟩⟩, ⟨.polynomial 114,[18, 44, 355, 13, 345],⟨areaIndex (0,1,7),true,(219727/1000000)⟩⟩,
    ⟨.polynomial 103,[59, 1, 409, 57, 58],⟨areaIndex (3,5,1),true,(115607/1000000)⟩⟩, ⟨.polynomial 127,[410, 79, 20, 367, 53],⟨areaIndex (5,1,8),true,(12187/100000)⟩⟩,
    ⟨.polynomial 128,[47, 363, 67, 80, 348],⟨areaIndex (1,7,9),true,(124239/1000000)⟩⟩, ⟨.polynomial 115,[415, 8, 411, 407, 338],⟨areaIndex (0,2,6),true,(1496/15625)⟩⟩,
    ⟨.polynomial 23,[416, 17, 412, 385, 340],⟨areaIndex (3,6,8),true,(166343/1000000)⟩⟩, ⟨.polynomial 25,[409, 17, 396, 0, 67],⟨areaIndex (3,6,7),true,(9733/62500)⟩⟩,
    ⟨.polynomial 26,[403, 18, 397, 40, 68],⟨areaIndex (5,6,7),true,(122589/500000)⟩⟩, ⟨.polynomial 86,[75, 19, 398, 20, 69],⟨areaIndex (1,6,7),true,(13609/50000)⟩⟩,
    ⟨.polynomial 27,[72, 383, 418, 55, 25],⟨areaIndex (0,5,7),true,(96307/500000)⟩⟩, ⟨.polynomial 129,[72, 370, 415, 75, 67],⟨areaIndex (2,8,9),true,(133827/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(133827/1000000)⟩, ⟨areaIndex (0,5,7),true,(96307/500000)⟩, ⟨areaIndex (1,6,7),true,(13609/50000)⟩,
    ⟨areaIndex (5,6,7),true,(122589/500000)⟩, ⟨areaIndex (3,6,7),true,(9733/62500)⟩, ⟨areaIndex (3,6,8),true,(166343/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(1496/15625)⟩, ⟨areaIndex (1,7,9),true,(124239/1000000)⟩, ⟨areaIndex (5,1,8),true,(12187/100000)⟩,
    ⟨areaIndex (3,5,1),true,(115607/1000000)⟩, ⟨areaIndex (0,1,7),true,(219727/1000000)⟩, ⟨areaIndex (5,1,8),true,(14719/125000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 116,[65, 371, 416, 67, 68],⟨areaIndex (3,8,9),true,(97023/1000000)⟩⟩, ⟨.polynomial 117,[62, 372, 417, 47, 69],⟨areaIndex (4,8,9),true,(50597/500000)⟩⟩,
    ⟨.polynomial 104,[31, 376, 30, 10, 363],⟨areaIndex (1,7,8),true,(35539/250000)⟩⟩, ⟨.polynomial 88,[45, 44, 42, 398, 53],⟨areaIndex (0,4,9),true,(5234/15625)⟩⟩,
    ⟨.polynomial 89,[399, 86, 52, 45, 54],⟨areaIndex (4,6,9),true,(19323/125000)⟩⟩, ⟨.polynomial 38,[400, 378, 4, 46, 57],⟨areaIndex (3,5,9),true,(261179/1000000)⟩⟩,
    ⟨.polynomial 39,[55, 58, 401, 377, 5],⟨areaIndex (4,1,9),false,(140313/250000)⟩⟩, ⟨.polynomial 43,[48, 376, 2, 380, 59],⟨areaIndex (5,6,9),true,(146051/500000)⟩⟩,
    ⟨.polynomial 44,[48, 377, 3, 379, 60],⟨areaIndex (1,6,9),true,(146051/500000)⟩⟩, ⟨.polynomial 118,[88, 375, 368],⟨areaIndex (0,4,1),false,(758499/1000000)⟩⟩,
    ⟨.polynomial 45,[16, 31, 26],⟨areaIndex (0,2,4),true,(2163/5000)⟩⟩, ⟨.polynomial 90,[377, 17, 30],⟨areaIndex (2,1,6),true,(7667/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(7667/62500)⟩, ⟨areaIndex (0,2,4),true,(2163/5000)⟩, ⟨areaIndex (0,4,1),false,(758499/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(146051/500000)⟩, ⟨areaIndex (5,6,9),true,(146051/500000)⟩, ⟨areaIndex (4,1,9),false,(140313/250000)⟩,
    ⟨areaIndex (3,5,9),true,(261179/1000000)⟩, ⟨areaIndex (4,6,9),true,(19323/125000)⟩, ⟨areaIndex (0,4,9),true,(5234/15625)⟩,
    ⟨areaIndex (1,7,8),true,(35539/250000)⟩, ⟨areaIndex (4,8,9),true,(50597/500000)⟩, ⟨areaIndex (3,8,9),true,(97023/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 91,[378, 85, 368],⟨areaIndex (0,1,8),false,(384429/500000)⟩⟩, ⟨.polynomial 91,[379, 42, 369],⟨areaIndex (0,2,8),false,(121661/250000)⟩⟩,
    ⟨.polynomial 91,[380, 87, 43],⟨areaIndex (2,1,8),true,(31643/40000)⟩⟩, ⟨.polynomial 119,[381, 46, 53],⟨areaIndex (2,1,9),true,(559977/1000000)⟩⟩,
    ⟨.polynomial 92,[22, 34, 417],⟨areaIndex (0,2,7),true,(75953/200000)⟩⟩, ⟨.polynomial 46,[23, 435, 32],⟨areaIndex (0,2,8),true,(355229/1000000)⟩⟩,
    ⟨.polynomial 46,[24, 4, 436],⟨areaIndex (2,6,8),false,(2979/10000)⟩⟩, ⟨.polynomial 47,[441, 39, 33],⟨areaIndex (0,3,5),true,(406759/1000000)⟩⟩,
    ⟨.polynomial 48,[442, 39, 411],⟨areaIndex (0,3,1),true,(405137/1000000)⟩⟩, ⟨.polynomial 106,[385, 86, 50],⟨areaIndex (3,1,8),true,(19179/40000)⟩⟩,
    ⟨.polynomial 49,[444, 40, 26],⟨areaIndex (0,3,7),true,(439749/1000000)⟩⟩, ⟨.polynomial 94,[445, 441, 28],⟨areaIndex (0,3,8),true,(352343/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(352343/1000000)⟩, ⟨areaIndex (0,3,7),true,(439749/1000000)⟩, ⟨areaIndex (3,1,8),true,(19179/40000)⟩,
    ⟨areaIndex (0,3,1),true,(405137/1000000)⟩, ⟨areaIndex (0,3,5),true,(406759/1000000)⟩, ⟨areaIndex (2,6,8),false,(2979/10000)⟩,
    ⟨areaIndex (0,2,8),true,(355229/1000000)⟩, ⟨areaIndex (0,2,7),true,(75953/200000)⟩, ⟨areaIndex (2,1,9),true,(559977/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(31643/40000)⟩, ⟨areaIndex (0,2,8),false,(121661/250000)⟩, ⟨areaIndex (0,1,8),false,(384429/500000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 50,[444, 25, 409],⟨areaIndex (0,4,5),true,(189307/500000)⟩⟩, ⟨.polynomial 51,[445, 35, 407],⟨areaIndex (0,4,1),true,(405727/1000000)⟩⟩,
    ⟨.polynomial 51,[16, 446, 408],⟨areaIndex (0,1,7),false,(572499/1000000)⟩⟩, ⟨.polynomial 95,[23, 443, 25],⟨areaIndex (0,4,8),true,(52917/100000)⟩⟩,
    ⟨.polynomial 120,[442, 435, 42],⟨areaIndex (2,3,5),true,(703/2500)⟩⟩, ⟨.polynomial 107,[443, 17, 420],⟨areaIndex (2,3,1),true,(4823/15625)⟩⟩,
    ⟨.polynomial 55,[390, 43, 415],⟨areaIndex (2,5,7),false,(332971/500000)⟩⟩, ⟨.polynomial 130,[390, 44, 413],⟨areaIndex (2,1,7),false,(379999/500000)⟩⟩,
    ⟨.polynomial 56,[439, 433, 35],⟨areaIndex (2,5,7),true,(215589/500000)⟩⟩, ⟨.polynomial 96,[69, 33, 406],⟨areaIndex (2,5,8),true,(744043/1000000)⟩⟩,
    ⟨.polynomial 97,[22, 435, 36],⟨areaIndex (2,1,7),true,(121963/250000)⟩⟩, ⟨.polynomial 131,[23, 391, 50],⟨areaIndex (1,6,8),false,(159507/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(159507/250000)⟩, ⟨areaIndex (2,1,7),true,(121963/250000)⟩, ⟨areaIndex (2,5,8),true,(744043/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(215589/500000)⟩, ⟨areaIndex (2,1,7),false,(379999/500000)⟩, ⟨areaIndex (2,5,7),false,(332971/500000)⟩,
    ⟨areaIndex (2,3,1),true,(4823/15625)⟩, ⟨areaIndex (2,3,5),true,(703/2500)⟩, ⟨areaIndex (0,4,8),true,(52917/100000)⟩,
    ⟨areaIndex (0,1,7),false,(572499/1000000)⟩, ⟨areaIndex (0,4,1),true,(405727/1000000)⟩, ⟨areaIndex (0,4,5),true,(189307/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 59,[70, 36, 404],⟨areaIndex (2,7,8),true,(460359/1000000)⟩⟩, ⟨.polynomial 108,[392, 432, 35],⟨areaIndex (3,8,9),false,(138067/1000000)⟩⟩,
    ⟨.polynomial 108,[393, 433, 37],⟨areaIndex (4,8,9),false,(71119/500000)⟩⟩, ⟨.polynomial 98,[33, 38, 412],⟨areaIndex (3,5,8),true,(225601/500000)⟩⟩,
    ⟨.polynomial 98,[394, 39, 413],⟨areaIndex (3,5,9),false,(398511/1000000)⟩⟩, ⟨.polynomial 99,[394, 40, 412],⟨areaIndex (3,1,9),false,(107349/250000)⟩⟩,
    ⟨.polynomial 121,[47, 4, 411],⟨areaIndex (3,6,9),true,(30319/250000)⟩⟩, ⟨.polynomial 122,[425, 423, 45],⟨areaIndex (4,1,6),true,(22909/50000)⟩⟩,
    ⟨.polynomial 110,[426, 56, 41],⟨areaIndex (4,1,8),true,(336713/1000000)⟩⟩, ⟨.polynomial 132,[427, 423, 52],⟨areaIndex (4,1,9),true,(310239/1000000)⟩⟩,
    ⟨.polynomial 62,[39, 7, 417],⟨areaIndex (4,1,8),false,(61049/100000)⟩⟩, ⟨.polynomial 64,[38, 418, 416],⟨areaIndex (1,6,8),true,(239051/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(239051/500000)⟩, ⟨areaIndex (4,1,8),false,(61049/100000)⟩, ⟨areaIndex (4,1,9),true,(310239/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(336713/1000000)⟩, ⟨areaIndex (4,1,6),true,(22909/50000)⟩, ⟨areaIndex (3,6,9),true,(30319/250000)⟩,
    ⟨areaIndex (3,1,9),false,(107349/250000)⟩, ⟨areaIndex (3,5,9),false,(398511/1000000)⟩, ⟨areaIndex (3,5,8),true,(225601/500000)⟩,
    ⟨areaIndex (4,8,9),false,(71119/500000)⟩, ⟨areaIndex (3,8,9),false,(138067/1000000)⟩, ⟨areaIndex (2,7,8),true,(460359/1000000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 68,[9],⟨areaIndex (4,5,9),true,(153381/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[29, 24, 79, 400, 399, 398, 397],⟨areaIndex (0,5,9),true,(227421/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[29, 24, 79, 401, 400, 399, 398],⟨areaIndex (0,1,9),true,(467373/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[28, 471, 79, 402, 401, 400, 399],⟨areaIndex (0,7,9),true,(290891/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[23, 463, 18, 403, 402, 401, 400],⟨areaIndex (2,5,9),true,(520011/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[467, 69, 68, 404, 403, 402, 401],⟨areaIndex (2,6,9),true,(119199/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[71, 67, 17, 405, 404, 403, 402],⟨areaIndex (2,7,9),true,(120481/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[446, 11, 7, 406, 405, 404, 403],⟨areaIndex (1,6,9),true,(148811/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[60, 436, 78, 407, 406, 405, 404],⟨areaIndex (6,7,9),true,(23137/125000)⟩⟩, ⟨.polynomial 72,[63, 474, 3],⟨areaIndex (0,2,9),true,(307943/1000000)⟩⟩,
    ⟨.polynomial 74,[8, 474, 431],⟨areaIndex (0,5,8),true,(320421/500000)⟩⟩, ⟨.polynomial 75,[8, 475, 430],⟨areaIndex (0,1,8),true,(653373/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(653373/1000000)⟩, ⟨areaIndex (0,5,8),true,(320421/500000)⟩, ⟨areaIndex (0,2,9),true,(307943/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(23137/125000)⟩, ⟨areaIndex (1,6,9),true,(148811/500000)⟩, ⟨areaIndex (2,7,9),true,(120481/500000)⟩,
    ⟨areaIndex (2,6,9),true,(119199/1000000)⟩, ⟨areaIndex (2,5,9),true,(520011/1000000)⟩, ⟨areaIndex (0,7,9),true,(290891/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(467373/1000000)⟩, ⟨areaIndex (0,5,9),true,(227421/500000)⟩, ⟨areaIndex (4,5,9),true,(153381/500000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 76,[8, 476, 428],⟨areaIndex (0,7,8),true,(476891/1000000)⟩⟩, ⟨.polynomial 4,[421, 28, 446],⟨areaIndex (2,4,7),false,(186061/500000)⟩⟩,
    ⟨.polynomial 133,[75, 27, 444],⟨areaIndex (2,4,1),true,(71821/100000)⟩⟩, ⟨.polynomial 5,[10, 63, 436],⟨areaIndex (2,5,8),true,(373419/500000)⟩⟩,
    ⟨.polynomial 78,[9, 64, 432],⟨areaIndex (2,7,8),true,(467789/1000000)⟩⟩, ⟨.polynomial 123,[18, 447, 77],⟨areaIndex (1,7,8),false,(415933/1000000)⟩⟩,
    ⟨.polynomial 124,[10, 437, 435],⟨areaIndex (1,6,8),true,(241811/500000)⟩⟩, ⟨.polynomial 79,[10, 436, 435],⟨areaIndex (6,7,8),true,(46387/125000)⟩⟩,
    ⟨.polynomial 100,[48, 486, 490, 9, 431],⟨areaIndex (0,5,6),true,(55603/250000)⟩⟩, ⟨.polynomial 101,[48, 487, 491, 9, 432],⟨areaIndex (0,1,6),true,(28091/125000)⟩⟩,
    ⟨.polynomial 81,[492, 9, 47, 488, 433],⟨areaIndex (0,6,7),true,(12163/62500)⟩⟩, ⟨.polynomial 112,[41, 6, 484, 36, 427],⟨areaIndex (2,3,7),true,(102333/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(102333/500000)⟩, ⟨areaIndex (0,6,7),true,(12163/62500)⟩, ⟨areaIndex (0,1,6),true,(28091/125000)⟩,
    ⟨areaIndex (0,5,6),true,(55603/250000)⟩, ⟨areaIndex (6,7,8),true,(46387/125000)⟩, ⟨areaIndex (1,6,8),true,(241811/500000)⟩,
    ⟨areaIndex (1,7,8),false,(415933/1000000)⟩, ⟨areaIndex (2,7,8),true,(467789/1000000)⟩, ⟨areaIndex (2,5,8),true,(373419/500000)⟩,
    ⟨areaIndex (2,4,1),true,(71821/100000)⟩, ⟨areaIndex (2,4,7),false,(186061/500000)⟩, ⟨areaIndex (0,7,8),true,(476891/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 11,[483, 473, 85, 479, 41],⟨areaIndex (2,4,6),true,(1161/10000)⟩⟩, ⟨.polynomial 134,[61, 8, 58, 474, 41],⟨areaIndex (2,6,8),true,(172309/1000000)⟩⟩,
    ⟨.polynomial 113,[83, 79, 34, 465, 427],⟨areaIndex (3,5,6),true,(98789/1000000)⟩⟩, ⟨.polynomial 135,[64, 457, 495, 12, 65],⟨areaIndex (2,4,7),true,(141101/1000000)⟩⟩,
    ⟨.polynomial 125,[496, 31, 48, 458, 66],⟨areaIndex (4,7,8),true,(53083/500000)⟩⟩, ⟨.polynomial 114,[17, 42, 443, 11, 433],⟨areaIndex (0,1,7),true,(257557/1000000)⟩⟩,
    ⟨.polynomial 127,[497, 75, 18, 454, 51],⟨areaIndex (5,1,8),true,(12923/100000)⟩⟩, ⟨.polynomial 128,[44, 450, 63, 76, 435],⟨areaIndex (1,7,9),true,(134789/1000000)⟩⟩,
    ⟨.polynomial 115,[502, 6, 498, 494, 425],⟨areaIndex (0,2,6),true,(97893/1000000)⟩⟩, ⟨.polynomial 23,[503, 14, 499, 472, 427],⟨areaIndex (3,6,8),true,(168541/1000000)⟩⟩,
    ⟨.polynomial 25,[496, 14, 483, 0, 63],⟨areaIndex (3,6,7),true,(84233/500000)⟩⟩, ⟨.polynomial 86,[71, 15, 484, 16, 64],⟨areaIndex (1,6,7),true,(18987/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(18987/62500)⟩, ⟨areaIndex (3,6,7),true,(84233/500000)⟩, ⟨areaIndex (3,6,8),true,(168541/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(97893/1000000)⟩, ⟨areaIndex (1,7,9),true,(134789/1000000)⟩, ⟨areaIndex (5,1,8),true,(12923/100000)⟩,
    ⟨areaIndex (0,1,7),true,(257557/1000000)⟩, ⟨areaIndex (4,7,8),true,(53083/500000)⟩, ⟨areaIndex (2,4,7),true,(141101/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(98789/1000000)⟩, ⟨areaIndex (2,6,8),true,(172309/1000000)⟩, ⟨areaIndex (2,4,6),true,(1161/10000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 27,[67, 469, 504, 51, 22],⟨areaIndex (0,5,7),true,(202669/1000000)⟩⟩, ⟨.polynomial 129,[67, 456, 501, 70, 72],⟨areaIndex (2,8,9),true,(27731/200000)⟩⟩,
    ⟨.polynomial 116,[62, 457, 502, 64, 73],⟨areaIndex (3,8,9),true,(20123/200000)⟩⟩, ⟨.polynomial 117,[59, 458, 503, 42, 74],⟨areaIndex (4,8,9),true,(3273/31250)⟩⟩,
    ⟨.polynomial 104,[28, 462, 27, 9, 449],⟨areaIndex (1,7,8),true,(74769/500000)⟩⟩, ⟨.polynomial 136,[25, 460, 3, 10, 445],⟨areaIndex (5,8,9),true,(23559/250000)⟩⟩,
    ⟨.polynomial 31,[75, 459, 16, 461, 54],⟨areaIndex (2,8,9),true,(17553/125000)⟩⟩, ⟨.polynomial 89,[486, 83, 48, 42, 50],⟨areaIndex (4,6,9),true,(80761/500000)⟩⟩,
    ⟨.polynomial 39,[50, 53, 487, 463, 5],⟨areaIndex (4,1,9),false,(52107/100000)⟩⟩, ⟨.polynomial 43,[44, 462, 1, 3, 54],⟨areaIndex (5,6,9),true,(307583/1000000)⟩⟩,
    ⟨.polynomial 44,[48, 463, 2, 465, 55],⟨areaIndex (1,6,9),true,(308453/1000000)⟩⟩, ⟨.polynomial 118,[84, 461, 454],⟨areaIndex (0,4,1),false,(149993/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,1),false,(149993/200000)⟩, ⟨areaIndex (1,6,9),true,(308453/1000000)⟩, ⟨areaIndex (5,6,9),true,(307583/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(52107/100000)⟩, ⟨areaIndex (4,6,9),true,(80761/500000)⟩, ⟨areaIndex (2,8,9),true,(17553/125000)⟩,
    ⟨areaIndex (5,8,9),true,(23559/250000)⟩, ⟨areaIndex (1,7,8),true,(74769/500000)⟩, ⟨areaIndex (4,8,9),true,(3273/31250)⟩,
    ⟨areaIndex (3,8,9),true,(20123/200000)⟩, ⟨areaIndex (2,8,9),true,(27731/200000)⟩, ⟨areaIndex (0,5,7),true,(202669/1000000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 90,[462, 15, 26],⟨areaIndex (2,1,6),true,(32603/250000)⟩⟩, ⟨.polynomial 91,[463, 79, 453],⟨areaIndex (0,1,8),false,(191041/250000)⟩⟩,
    ⟨.polynomial 91,[464, 38, 454],⟨areaIndex (0,2,8),false,(23301/50000)⟩⟩, ⟨.polynomial 119,[465, 41, 48],⟨areaIndex (2,1,9),true,(583107/1000000)⟩⟩,
    ⟨.polynomial 92,[19, 29, 501],⟨areaIndex (0,2,7),true,(385501/1000000)⟩⟩, ⟨.polynomial 46,[20, 519, 27],⟨areaIndex (0,2,8),true,(181601/500000)⟩⟩,
    ⟨.polynomial 46,[21, 3, 520],⟨areaIndex (2,6,8),false,(275127/1000000)⟩⟩, ⟨.polynomial 47,[525, 34, 28],⟨areaIndex (0,3,5),true,(414201/1000000)⟩⟩,
    ⟨.polynomial 48,[526, 34, 495],⟨areaIndex (0,3,1),true,(51341/125000)⟩⟩, ⟨.polynomial 106,[469, 81, 45],⟨areaIndex (3,1,8),true,(501541/1000000)⟩⟩,
    ⟨.polynomial 94,[528, 524, 24],⟨areaIndex (0,3,8),true,(354541/1000000)⟩⟩, ⟨.polynomial 50,[527, 22, 492],⟨areaIndex (0,4,5),true,(388669/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(388669/1000000)⟩, ⟨areaIndex (0,3,8),true,(354541/1000000)⟩, ⟨areaIndex (3,1,8),true,(501541/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(51341/125000)⟩, ⟨areaIndex (0,3,5),true,(414201/1000000)⟩, ⟨areaIndex (2,6,8),false,(275127/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(181601/500000)⟩, ⟨areaIndex (0,2,7),true,(385501/1000000)⟩, ⟨areaIndex (2,1,9),true,(583107/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(23301/50000)⟩, ⟨areaIndex (0,1,8),false,(191041/250000)⟩, ⟨areaIndex (2,1,6),true,(32603/250000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 51,[528, 30, 490],⟨areaIndex (0,4,1),true,(443557/1000000)⟩⟩, ⟨.polynomial 51,[13, 529, 491],⟨areaIndex (0,1,7),false,(112793/200000)⟩⟩,
    ⟨.polynomial 52,[60, 526, 20],⟨areaIndex (0,5,8),true,(321039/500000)⟩⟩, ⟨.polynomial 53,[13, 527, 482],⟨areaIndex (0,1,9),false,(144541/250000)⟩⟩,
    ⟨.polynomial 120,[526, 519, 37],⟨areaIndex (2,3,5),true,(284789/1000000)⟩⟩, ⟨.polynomial 107,[527, 16, 504],⟨areaIndex (2,3,1),true,(79103/250000)⟩⟩,
    ⟨.polynomial 130,[473, 38, 496],⟨areaIndex (2,1,7),false,(151251/200000)⟩⟩, ⟨.polynomial 96,[62, 24, 25],⟨areaIndex (2,5,8),true,(754671/1000000)⟩⟩,
    ⟨.polynomial 97,[19, 517, 32],⟨areaIndex (2,1,7),true,(131801/250000)⟩⟩, ⟨.polynomial 131,[20, 473, 43],⟨areaIndex (1,6,8),false,(39029/62500)⟩⟩,
    ⟨.polynomial 58,[18, 27, 489],⟨areaIndex (2,1,8),true,(816531/1000000)⟩⟩, ⟨.polynomial 58,[475, 28, 490],⟨areaIndex (2,1,9),false,(693761/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,1,9),false,(693761/1000000)⟩, ⟨areaIndex (2,1,8),true,(816531/1000000)⟩, ⟨areaIndex (1,6,8),false,(39029/62500)⟩,
    ⟨areaIndex (2,1,7),true,(131801/250000)⟩, ⟨areaIndex (2,5,8),true,(754671/1000000)⟩, ⟨areaIndex (2,1,7),false,(151251/200000)⟩,
    ⟨areaIndex (2,3,1),true,(79103/250000)⟩, ⟨areaIndex (2,3,5),true,(284789/1000000)⟩, ⟨areaIndex (0,1,9),false,(144541/250000)⟩,
    ⟨areaIndex (0,5,8),true,(321039/500000)⟩, ⟨areaIndex (0,1,7),false,(112793/200000)⟩, ⟨areaIndex (0,4,1),true,(443557/1000000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 59,[65, 29, 488],⟨areaIndex (2,7,8),true,(237193/500000)⟩⟩, ⟨.polynomial 108,[476, 516, 33],⟨areaIndex (3,8,9),false,(5381/40000)⟩⟩,
    ⟨.polynomial 108,[477, 517, 35],⟨areaIndex (4,8,9),false,(69323/500000)⟩⟩, ⟨.polynomial 98,[477, 36, 33],⟨areaIndex (3,5,9),false,(393683/1000000)⟩⟩,
    ⟨.polynomial 121,[42, 2, 493],⟨areaIndex (3,6,9),true,(15877/125000)⟩⟩, ⟨.polynomial 122,[507, 505, 41],⟨areaIndex (4,1,6),true,(7653/15625)⟩⟩,
    ⟨.polynomial 132,[508, 504, 46],⟨areaIndex (4,1,9),true,(320789/1000000)⟩⟩, ⟨.polynomial 62,[34, 4, 498],⟨areaIndex (4,1,8),false,(141679/250000)⟩⟩,
    ⟨.polynomial 63,[34, 38, 497],⟨areaIndex (5,6,8),true,(494819/1000000)⟩⟩, ⟨.polynomial 64,[34, 500, 498],⟨areaIndex (1,6,8),true,(494453/1000000)⟩⟩,
    ⟨.polynomial 64,[12, 501, 499],⟨areaIndex (1,6,9),false,(6851/15625)⟩⟩, ⟨.polynomial 67,[9],⟨areaIndex (0,3,9),true,(12579/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(12579/40000)⟩, ⟨areaIndex (1,6,9),false,(6851/15625)⟩, ⟨areaIndex (1,6,8),true,(494453/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(494819/1000000)⟩, ⟨areaIndex (4,1,8),false,(141679/250000)⟩, ⟨areaIndex (4,1,9),true,(320789/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(7653/15625)⟩, ⟨areaIndex (3,6,9),true,(15877/125000)⟩, ⟨areaIndex (3,5,9),false,(393683/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(69323/500000)⟩, ⟨areaIndex (3,8,9),false,(5381/40000)⟩, ⟨areaIndex (2,7,8),true,(237193/500000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 68,[9],⟨areaIndex (4,5,9),true,(155177/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[29, 25, 22, 484, 483, 482, 481],⟨areaIndex (0,5,9),true,(464743/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[29, 25, 74, 485, 484, 483, 482],⟨areaIndex (0,1,9),true,(485857/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[22, 546, 19, 486, 485, 484, 483],⟨areaIndex (2,5,9),true,(524541/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[550, 63, 62, 487, 486, 485, 484],⟨areaIndex (2,6,9),true,(120929/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[65, 61, 16, 488, 487, 486, 485],⟨areaIndex (2,7,9),true,(62333/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[529, 12, 8, 489, 488, 487, 486],⟨areaIndex (1,6,9),true,(310703/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[56, 519, 71, 490, 489, 488, 487],⟨areaIndex (6,7,9),true,(94713/500000)⟩⟩,
    ⟨.polynomial 72,[59, 557, 3],⟨areaIndex (0,2,9),true,(155911/500000)⟩⟩, ⟨.polynomial 75,[6, 557, 512],⟨areaIndex (0,1,8),true,(671857/1000000)⟩⟩,
    ⟨.polynomial 133,[66, 25, 524],⟨areaIndex (2,4,1),true,(152261/200000)⟩⟩, ⟨.polynomial 77,[550, 69, 14],⟨areaIndex (2,5,8),true,(11877/15625)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11877/15625)⟩, ⟨areaIndex (2,4,1),true,(152261/200000)⟩, ⟨areaIndex (0,1,8),true,(671857/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(155911/500000)⟩, ⟨areaIndex (6,7,9),true,(94713/500000)⟩, ⟨areaIndex (1,6,9),true,(310703/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(62333/250000)⟩, ⟨areaIndex (2,6,9),true,(120929/1000000)⟩, ⟨areaIndex (2,5,9),true,(524541/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(485857/1000000)⟩, ⟨areaIndex (0,5,9),true,(464743/1000000)⟩, ⟨areaIndex (4,5,9),true,(155177/500000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 78,[6, 53, 512],⟨areaIndex (2,7,8),true,(120689/250000)⟩⟩, ⟨.polynomial 123,[17, 527, 68],⟨areaIndex (1,7,8),false,(7351/20000)⟩⟩,
    ⟨.polynomial 124,[7, 517, 515],⟨areaIndex (1,6,8),true,(496703/1000000)⟩⟩, ⟨.polynomial 79,[7, 516, 515],⟨areaIndex (6,7,8),true,(187713/500000)⟩⟩,
    ⟨.polynomial 101,[43, 566, 570, 6, 511],⟨areaIndex (0,1,6),true,(2873/12500)⟩⟩, ⟨.polynomial 112,[35, 4, 562, 32, 505],⟨areaIndex (2,3,7),true,(108813/500000)⟩⟩,
    ⟨.polynomial 137,[36, 59, 563, 50, 506],⟨areaIndex (2,3,9),true,(106409/1000000)⟩⟩, ⟨.polynomial 138,[8, 552, 75, 54, 36],⟨areaIndex (2,4,6),true,(117953/1000000)⟩⟩,
    ⟨.polynomial 134,[55, 7, 33, 553, 37],⟨areaIndex (2,6,8),true,(183661/1000000)⟩⟩, ⟨.polynomial 114,[11, 36, 519, 7, 509],⟨areaIndex (0,1,7),true,(76457/250000)⟩⟩,
    ⟨.polynomial 127,[573, 65, 12, 530, 44],⟨areaIndex (5,1,8),true,(135451/1000000)⟩⟩, ⟨.polynomial 115,[577, 2, 573, 569, 500],⟨areaIndex (0,2,6),true,(51041/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(51041/500000)⟩, ⟨areaIndex (5,1,8),true,(135451/1000000)⟩, ⟨areaIndex (0,1,7),true,(76457/250000)⟩,
    ⟨areaIndex (2,6,8),true,(183661/1000000)⟩, ⟨areaIndex (2,4,6),true,(117953/1000000)⟩, ⟨areaIndex (2,3,9),true,(106409/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(108813/500000)⟩, ⟨areaIndex (0,1,6),true,(2873/12500)⟩, ⟨areaIndex (6,7,8),true,(187713/500000)⟩,
    ⟨areaIndex (1,6,8),true,(496703/1000000)⟩, ⟨areaIndex (1,7,8),false,(7351/20000)⟩, ⟨areaIndex (2,7,8),true,(120689/250000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 23,[578, 9, 574, 547, 502],⟨areaIndex (3,6,8),true,(34473/200000)⟩⟩, ⟨.polynomial 25,[571, 9, 558, 0, 54],⟨areaIndex (3,6,7),true,(185167/1000000)⟩⟩,
    ⟨.polynomial 86,[61, 10, 559, 11, 55],⟨areaIndex (1,6,7),true,(86463/250000)⟩⟩, ⟨.polynomial 28,[58, 541, 579, 42, 49],⟨areaIndex (2,4,7),true,(37627/250000)⟩⟩,
    ⟨.polynomial 129,[58, 531, 576, 41, 62],⟨areaIndex (2,8,9),true,(5743/40000)⟩⟩, ⟨.polynomial 116,[54, 532, 577, 55, 63],⟨areaIndex (3,8,9),true,(52093/500000)⟩⟩,
    ⟨.polynomial 136,[18, 533, 1, 7, 518],⟨areaIndex (5,8,9),true,(48609/500000)⟩⟩, ⟨.polynomial 88,[31, 30, 29, 558, 39],⟨areaIndex (0,4,9),true,(178849/500000)⟩⟩,
    ⟨.polynomial 35,[0, 535, 580, 37, 52],⟨areaIndex (4,8,9),true,(109137/1000000)⟩⟩, ⟨.polynomial 36,[14, 32, 29, 560, 41],⟨areaIndex (2,4,9),true,(103899/500000)⟩⟩,
    ⟨.polynomial 139,[66, 535, 29, 537, 35],⟨areaIndex (2,8,9),true,(9333/62500)⟩⟩, ⟨.polynomial 89,[562, 73, 42, 34, 43],⟨areaIndex (4,6,9),true,(172791/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(172791/1000000)⟩, ⟨areaIndex (2,8,9),true,(9333/62500)⟩, ⟨areaIndex (2,4,9),true,(103899/500000)⟩,
    ⟨areaIndex (4,8,9),true,(109137/1000000)⟩, ⟨areaIndex (0,4,9),true,(178849/500000)⟩, ⟨areaIndex (5,8,9),true,(48609/500000)⟩,
    ⟨areaIndex (3,8,9),true,(52093/500000)⟩, ⟨areaIndex (2,8,9),true,(5743/40000)⟩, ⟨areaIndex (2,4,7),true,(37627/250000)⟩,
    ⟨areaIndex (1,6,7),true,(86463/250000)⟩, ⟨areaIndex (3,6,7),true,(185167/1000000)⟩, ⟨areaIndex (3,6,8),true,(34473/200000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 43,[35, 537, 0, 5, 45],⟨areaIndex (5,6,9),true,(329337/1000000)⟩⟩, ⟨.polynomial 44,[42, 538, 1, 540, 46],⟨areaIndex (1,6,9),true,(8277/25000)⟩⟩,
    ⟨.polynomial 44,[47, 39, 2, 541, 539],⟨areaIndex (4,1,9),false,(480879/1000000)⟩⟩, ⟨.polynomial 90,[537, 15, 22],⟨areaIndex (2,1,6),true,(139713/1000000)⟩⟩,
    ⟨.polynomial 91,[538, 30, 528],⟨areaIndex (0,2,8),false,(27971/62500)⟩⟩, ⟨.polynomial 119,[539, 32, 53],⟨areaIndex (0,1,9),false,(143537/250000)⟩⟩,
    ⟨.polynomial 119,[540, 33, 39],⟨areaIndex (2,1,9),true,(60547/100000)⟩⟩, ⟨.polynomial 46,[19, 2, 593],⟨areaIndex (2,6,8),false,(126227/500000)⟩⟩,
    ⟨.polynomial 48,[598, 27, 567],⟨areaIndex (0,3,1),true,(2599/6250)⟩⟩, ⟨.polynomial 51,[597, 23, 559],⟨areaIndex (0,4,1),true,(122957/250000)⟩⟩,
    ⟨.polynomial 140,[14, 4, 7],⟨areaIndex (0,4,1),false,(697329/1000000)⟩⟩, ⟨.polynomial 107,[593, 7, 570],⟨areaIndex (2,3,1),true,(325713/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(325713/1000000)⟩, ⟨areaIndex (0,4,1),false,(697329/1000000)⟩, ⟨areaIndex (0,4,1),true,(122957/250000)⟩,
    ⟨areaIndex (0,3,1),true,(2599/6250)⟩, ⟨areaIndex (2,6,8),false,(126227/500000)⟩, ⟨areaIndex (2,1,9),true,(60547/100000)⟩,
    ⟨areaIndex (0,1,9),false,(143537/250000)⟩, ⟨areaIndex (0,2,8),false,(27971/62500)⟩, ⟨areaIndex (2,1,6),true,(139713/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(480879/1000000)⟩, ⟨areaIndex (1,6,9),true,(8277/25000)⟩, ⟨areaIndex (5,6,9),true,(329337/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 141,[14, 60, 9],⟨areaIndex (2,4,1),false,(483421/500000)⟩⟩, ⟨.polynomial 97,[9, 582, 22],⟨areaIndex (2,1,7),true,(115713/200000)⟩⟩,
    ⟨.polynomial 131,[10, 538, 29],⟨areaIndex (1,6,8),false,(603811/1000000)⟩⟩, ⟨.polynomial 58,[8, 16, 554],⟨areaIndex (2,1,8),true,(423899/500000)⟩⟩,
    ⟨.polynomial 58,[540, 17, 555],⟨areaIndex (2,1,9),false,(684857/1000000)⟩⟩, ⟨.polynomial 59,[47, 18, 553],⟨areaIndex (2,7,8),true,(24583/50000)⟩⟩,
    ⟨.polynomial 108,[541, 581, 21],⟨areaIndex (3,8,9),false,(32531/250000)⟩⟩, ⟨.polynomial 108,[542, 582, 25],⟨areaIndex (4,8,9),false,(5403/40000)⟩⟩,
    ⟨.polynomial 98,[542, 26, 25],⟨areaIndex (3,5,9),false,(38713/100000)⟩⟩, ⟨.polynomial 121,[32, 2, 558],⟨areaIndex (3,6,9),true,(135241/1000000)⟩⟩,
    ⟨.polynomial 64,[20, 561, 559],⟨areaIndex (1,6,8),true,(12927/25000)⟩⟩, ⟨.polynomial 64,[8, 562, 560],⟨areaIndex (1,6,9),false,(417811/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(417811/1000000)⟩, ⟨areaIndex (1,6,8),true,(12927/25000)⟩, ⟨areaIndex (3,6,9),true,(135241/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(38713/100000)⟩, ⟨areaIndex (4,8,9),false,(5403/40000)⟩, ⟨areaIndex (3,8,9),false,(32531/250000)⟩,
    ⟨areaIndex (2,7,8),true,(24583/50000)⟩, ⟨areaIndex (2,1,9),false,(684857/1000000)⟩, ⟨areaIndex (2,1,8),true,(423899/500000)⟩,
    ⟨areaIndex (1,6,8),false,(603811/1000000)⟩, ⟨areaIndex (2,1,7),true,(115713/200000)⟩, ⟨areaIndex (2,4,1),false,(483421/500000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 68,[4],⟨areaIndex (4,5,9),true,(12557/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[16, 15, 51, 544, 543, 542, 541],⟨areaIndex (0,1,9),true,(253193/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[608, 42, 41, 545, 544, 543, 542],⟨areaIndex (2,6,9),true,(124531/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[45, 35, 9, 546, 545, 544, 543],⟨areaIndex (2,7,9),true,(130927/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[38, 576, 48, 547, 546, 545, 544],⟨areaIndex (6,7,9),true,(195161/1000000)⟩⟩, ⟨.polynomial 142,[18, 617, 579],⟨areaIndex (0,1,7),false,(511329/1000000)⟩⟩,
    ⟨.polynomial 75,[4, 614, 569],⟨areaIndex (0,1,8),true,(346193/500000)⟩⟩, ⟨.polynomial 133,[39, 17, 581],⟨areaIndex (2,4,1),true,(822073/1000000)⟩⟩,
    ⟨.polynomial 133,[19, 40, 582],⟨areaIndex (2,1,7),false,(361667/500000)⟩⟩, ⟨.polynomial 143,[608, 6, 32],⟨areaIndex (2,5,9),true,(136717/250000)⟩⟩,
    ⟨.polynomial 78,[6, 35, 570],⟨areaIndex (2,7,8),true,(252091/500000)⟩⟩, ⟨.polynomial 79,[6, 572, 571],⟨areaIndex (6,7,8),true,(381161/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(381161/1000000)⟩, ⟨areaIndex (2,7,8),true,(252091/500000)⟩, ⟨areaIndex (2,5,9),true,(136717/250000)⟩,
    ⟨areaIndex (2,1,7),false,(361667/500000)⟩, ⟨areaIndex (2,4,1),true,(822073/1000000)⟩, ⟨areaIndex (0,1,8),true,(346193/500000)⟩,
    ⟨areaIndex (0,1,7),false,(511329/1000000)⟩, ⟨areaIndex (6,7,9),true,(195161/1000000)⟩, ⟨areaIndex (2,7,9),true,(130927/500000)⟩,
    ⟨areaIndex (2,6,9),true,(124531/1000000)⟩, ⟨areaIndex (0,1,9),true,(253193/500000)⟩, ⟨areaIndex (4,5,9),true,(12557/40000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 101,[27, 622, 626, 5, 567],⟨areaIndex (0,1,6),true,(58821/250000)⟩⟩, ⟨.polynomial 137,[25, 38, 618, 30, 561],⟨areaIndex (2,3,9),true,(28297/250000)⟩⟩,
    ⟨.polynomial 138,[6, 607, 46, 34, 5],⟨areaIndex (2,4,6),true,(26953/200000)⟩⟩, ⟨.polynomial 134,[35, 4, 23, 608, 6],⟨areaIndex (2,6,8),true,(41277/200000)⟩⟩,
    ⟨.polynomial 115,[630, 0, 626, 622, 553],⟨areaIndex (0,2,6),true,(110467/1000000)⟩⟩, ⟨.polynomial 24,[631, 5, 627, 51, 554],⟨areaIndex (0,6,7),true,(208963/1000000)⟩⟩,
    ⟨.polynomial 86,[38, 6, 611, 19, 34],⟨areaIndex (1,6,7),true,(16057/40000)⟩⟩, ⟨.polynomial 144,[631, 0, 1, 593, 13],⟨areaIndex (4,6,7),true,(13877/125000)⟩⟩,
    ⟨.polynomial 36,[6, 19, 10, 607, 23],⟨areaIndex (2,4,9),true,(111579/500000)⟩⟩, ⟨.polynomial 89,[608, 44, 23, 20, 24],⟨areaIndex (4,6,9),true,(188783/1000000)⟩⟩,
    ⟨.polynomial 44,[26, 22, 0, 585, 583],⟨areaIndex (4,1,9),false,(209027/500000)⟩⟩, ⟨.polynomial 90,[581, 6, 10],⟨areaIndex (2,1,6),true,(76771/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(76771/500000)⟩, ⟨areaIndex (4,1,9),false,(209027/500000)⟩, ⟨areaIndex (4,6,9),true,(188783/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111579/500000)⟩, ⟨areaIndex (4,6,7),true,(13877/125000)⟩, ⟨areaIndex (1,6,7),true,(16057/40000)⟩,
    ⟨areaIndex (0,6,7),true,(208963/1000000)⟩, ⟨areaIndex (0,2,6),true,(110467/1000000)⟩, ⟨areaIndex (2,6,8),true,(41277/200000)⟩,
    ⟨areaIndex (2,4,6),true,(26953/200000)⟩, ⟨areaIndex (2,3,9),true,(28297/250000)⟩, ⟨areaIndex (0,1,6),true,(58821/250000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 141,[3, 31, 1],⟨areaIndex (2,4,1),false,(879753/1000000)⟩⟩, ⟨.polynomial 122,[599, 5, 6],⟨areaIndex (4,1,6),true,(605441/1000000)⟩⟩,
    ⟨.polynomial 145,[11, 2, 0],⟨areaIndex (2,4,1),true,(223437/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,1),true,(223437/250000)⟩, ⟨areaIndex (4,1,6),true,(605441/1000000)⟩, ⟨areaIndex (2,4,1),false,(879753/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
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
  have hb46 := replay_sound hs hx hrel hb45 areaSteps46_checked
  have hb47 := replay_sound hs hx hrel hb46 areaSteps47_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (2,4,1)) (low := (223437/250000)) (high := (879753/1000000)) hb47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpppmpmmmmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
