module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rmpp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
    (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false),
    (⟨0,2,5,6,7⟩, Bracket.fact (0,5,6) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false),
    (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false),
    (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,2,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨8,0,2,6,9⟩, Bracket.fact (8,0,6) false),
    (⟨9,0,2,6,8⟩, Bracket.fact (9,0,6) false)]

def initialStep0Signs : List SFact := (applyTrace starting initialStep0).getD []

theorem initialStep0_checked : applyTrace starting initialStep0 = some initialStep0Signs := by
  decide +kernel

def derived : List SFact := initialStep0Signs

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) derived := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 initialStep0_checked
  exact hs1

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def factor1 : Polynomial := [(-1,[0, 1]), (1,[1, 5]), ((-93/1000),[])]

def factor2 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor3 : Polynomial := [(1,[6]), (1,[0, 4]), (-1,[4, 7]), (-1,[0, 6]), ((-93/1000),[])]

def factor4 : Polynomial := [(-1,[0, 6]), (1,[6, 9]), (1,[0, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor5 : Polynomial := [(1,[0, 6]), (-1,[6, 11]), (-1,[0, 10]), (1,[7, 10]), ((-279/1000),[])]

def factor6 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor9 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor10 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor11 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor12 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[7]), (-1,[13]), (-1,[3, 6]), (1,[6, 13]), (1,[3, 12]), (-1,[7, 12]), ((-93/1000),[])]

def factor14 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor15 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor16 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor17 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor18 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor19 : Polynomial := [(1,[5]), (-1,[3])]

def factor20 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor21 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor22 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

def factor23 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor24 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]

theorem factor0_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor0.eval z := by
  have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor0,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor1_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor1.eval z := by
  have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor1,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor2_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor2.eval z := by
  have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor2,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor3_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor3.eval z := by
  have hb := p.signed_clearance 0 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor3,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor4_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor4.eval z := by
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor4,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor5_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor5.eval z := by
  have hb := p.one_cost 0 8 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor7,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor8_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor8.eval z := by
  have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 4 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.signed_clearance 4 6 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := (p.barycentric_line (V 4) (V 1)).1
  change min (3*sarea (V 4) (V 1) (V 3)) (5*sarea (V 4) (V 1) (V 3)) + min (3*sarea (V 4) (V 1) (V 4)) (5*sarea (V 4) (V 1) (V 4)) + min (3*sarea (V 4) (V 1) (V 8)) (5*sarea (V 4) (V 1) (V 8)) ≤ 11*sarea (V 4) (V 1) (V 9) at hb
  have hcC : 3*Bracket.eval W (4,1,3) ≤ 5*Bracket.eval W (4,1,3) := by
    have hd : 0 < Bracket.eval W (4,1,3) := (show OrientHolds true (Bracket.eval W (4,1,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 4) (V 1) (V 3) ≤ 5*sarea (V 4) (V 1) (V 3) at hcC
  have hcR : 3*Bracket.eval W (4,1,8) ≤ 5*Bracket.eval W (4,1,8) := by
    have hd : 0 < Bracket.eval W (4,1,8) := (show OrientHolds true (Bracket.eval W (4,1,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 4) (V 1) (V 8) ≤ 5*sarea (V 4) (V 1) (V 8) at hcR
  simp only [sarea_self₁₃, mul_zero, min_self, min_eq_left hcC, min_eq_left hcR] at hb
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor19.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor20.eval z := by
  have hb := p.side_support
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor21.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor22.eval z := by
  have hb := p.top_budget
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor23.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor24.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p, factor20_nonneg p, factor21_nonneg p, factor22_nonneg p, factor23_nonneg p, factor24_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(112307/500000)), ((93/250),(606561/1000000)), ((6940/8963),(895037/1000000)), ((113977/1000000),(1189441/2023000)), ((6940/8963),(184947/200000)), ((15159/133000),(86849/100000)), ((463049/1000000),(219663/250000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(86849/100000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,4,true,(113977/1000000)⟩, ⟨5,7,true,(463049/1000000)⟩, ⟨6,13,true,(277049/1000000)⟩, ⟨7,11,true,(18787/100000)⟩, ⟨8,2,false,(606561/1000000)⟩, ⟨10,3,false,(895037/1000000)⟩, ⟨10,8,true,(263009/500000)⟩, ⟨10,9,true,(879257/1000000)⟩, ⟨11,7,false,(895037/1000000)⟩, ⟨12,6,false,(86849/100000)⟩, ⟨14,8,false,(220091/250000)⟩, ⟨15,12,false,(86849/100000)⟩, ⟨16,5,false,(184947/200000)⟩, ⟨17,7,false,(219663/250000)⟩, ⟨20,1,false,(112307/500000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(127673/250000)), ((126369/1000000),(112307/500000)), ((402277/1000000),(120441/200000)), ((31331/40000),(438329/500000)), ((126369/1000000),(114177/200000)), ((6940/8963),(184947/200000)), ((67239/500000),(86849/100000)), ((29187/62500),(219663/250000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((24209/125000),(214133/500000)), ((706489/1000000),(86849/100000)), ((8781/31250),(132577/250000))]

def cuts1 : List Cut := [⟨20,3,true,(31331/40000)⟩, ⟨21,2,true,(402277/1000000)⟩, ⟨22,4,false,(114177/200000)⟩, ⟨23,12,true,(706489/1000000)⟩, ⟨24,13,false,(132577/250000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(127673/250000)⟩, ⟨1,1,true,(126369/1000000)⟩, ⟨2,4,true,(126369/1000000)⟩, ⟨3,6,true,(67239/500000)⟩, ⟨5,7,true,(29187/62500)⟩, ⟨6,13,true,(8781/31250)⟩, ⟨7,11,true,(24209/125000)⟩, ⟨8,2,false,(120441/200000)⟩, ⟨8,11,false,(214133/500000)⟩, ⟨10,3,false,(438329/500000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(127673/250000)), ((126369/1000000),(104179/500000)), ((209021/500000),(120441/200000)), ((158877/200000),(438329/500000)), ((126369/1000000),(451249/1000000)), ((31331/40000),(889861/1000000)), ((67239/500000),(419693/500000)), ((29187/62500),(82527/100000)), ((138871/250000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((24209/125000),(214133/500000)), ((142731/200000),(431917/500000)), ((8781/31250),(515281/1000000))]

def cuts2 : List Cut := [⟨10,4,false,(451249/1000000)⟩, ⟨10,8,true,(138871/250000)⟩, ⟨10,9,true,(183881/200000)⟩, ⟨11,7,false,(82527/100000)⟩, ⟨12,6,false,(431917/500000)⟩, ⟨13,6,false,(419693/500000)⟩, ⟨14,8,false,(878281/1000000)⟩, ⟨15,12,false,(431917/500000)⟩, ⟨16,5,false,(889861/1000000)⟩, ⟨18,13,false,(520263/1000000)⟩, ⟨19,5,true,(31331/40000)⟩, ⟨20,1,false,(104179/500000)⟩, ⟨20,3,true,(158877/200000)⟩, ⟨21,2,true,(209021/500000)⟩, ⟨23,12,true,(142731/200000)⟩, ⟨24,13,false,(515281/1000000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((39089/200000),(221757/500000)), ((5357/40000),(104179/500000)), ((209021/500000),(147133/250000)), ((158877/200000),(43753/50000)), ((5357/40000),(21299/50000)), ((31331/40000),(889861/1000000)), ((38111/200000),(419693/500000)), ((118239/250000),(82527/100000)), ((293113/500000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((198599/1000000),(198621/500000)), ((71459/100000),(431917/500000)), ((286913/1000000),(255867/500000))]

def cuts3 : List Cut := [⟨0,0,true,(39089/200000)⟩, ⟨1,0,false,(221757/500000)⟩, ⟨1,1,true,(5357/40000)⟩, ⟨2,4,true,(5357/40000)⟩, ⟨3,6,true,(160793/1000000)⟩, ⟨4,6,true,(38111/200000)⟩, ⟨5,7,true,(118239/250000)⟩, ⟨6,13,true,(286913/1000000)⟩, ⟨7,11,true,(198599/1000000)⟩, ⟨8,2,false,(147133/250000)⟩, ⟨8,11,false,(198621/500000)⟩, ⟨9,12,true,(71459/100000)⟩, ⟨9,13,false,(255867/500000)⟩, ⟨10,3,false,(43753/50000)⟩, ⟨10,4,false,(21299/50000)⟩, ⟨10,8,true,(293113/500000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((51143/250000),(2737/6250)), ((136201/1000000),(3233/15625)), ((52401/125000),(147133/250000)), ((200329/250000),(43753/50000)), ((136201/1000000),(21299/50000)), ((158877/200000),(443693/500000)), ((38111/200000),(823119/1000000)), ((118239/250000),(794041/1000000)), ((293113/500000),(54831/62500)), ((930663/1000000),1), ((23/25),1), ((198599/1000000),(198621/500000)), ((71459/100000),(21563/25000)), ((286913/1000000),(253047/500000))]

def cuts4 : List Cut := [⟨10,9,true,(930663/1000000)⟩, ⟨11,7,false,(794041/1000000)⟩, ⟨13,6,false,(823119/1000000)⟩, ⟨14,8,false,(54831/62500)⟩, ⟨15,12,false,(21563/25000)⟩, ⟨16,5,false,(443693/500000)⟩, ⟨18,13,false,(102009/200000)⟩, ⟨19,5,true,(158877/200000)⟩, ⟨20,1,false,(3233/15625)⟩, ⟨20,3,true,(200329/250000)⟩, ⟨21,2,true,(52401/125000)⟩, ⟨24,13,false,(253047/500000)⟩, ⟨0,0,true,(51143/250000)⟩, ⟨1,0,false,(2737/6250)⟩, ⟨1,1,true,(136201/1000000)⟩, ⟨2,4,true,(136201/1000000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((51143/250000),(2737/6250)), ((136201/1000000),(3233/15625)), ((52401/125000),(291623/500000)), ((200329/250000),(874511/1000000)), ((136201/1000000),(409217/1000000)), ((158877/200000),(110731/125000)), ((201997/1000000),(820693/1000000)), ((95731/200000),(395893/500000)), ((15107/25000),(875977/1000000)), ((937203/1000000),1), ((23/25),1), ((205601/1000000),(197341/500000)), ((71957/100000),(107621/125000)), ((14621/50000),(253047/500000))]

def cuts5 : List Cut := [⟨4,6,true,(201997/1000000)⟩, ⟨5,7,true,(95731/200000)⟩, ⟨6,13,true,(14621/50000)⟩, ⟨7,11,true,(205601/1000000)⟩, ⟨8,2,false,(291623/500000)⟩, ⟨8,11,false,(197341/500000)⟩, ⟨9,12,true,(71957/100000)⟩, ⟨10,3,false,(874511/1000000)⟩, ⟨10,4,false,(409217/1000000)⟩, ⟨10,8,true,(15107/25000)⟩, ⟨10,9,true,(937203/1000000)⟩, ⟨11,7,false,(395893/500000)⟩, ⟨13,6,false,(820693/1000000)⟩, ⟨14,8,false,(875977/1000000)⟩, ⟨15,12,false,(107621/125000)⟩, ⟨16,5,false,(110731/125000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((6501/31250),(217649/500000)), ((27441/200000),(103207/500000)), ((13123/31250),(18159/31250)), ((803427/1000000),(874511/1000000)), ((27441/200000),(409217/1000000)), ((200329/250000),(110731/125000)), ((52771/250000),(820693/1000000)), ((121259/250000),(395893/500000)), ((15107/25000),(875977/1000000)), ((937203/1000000),1), ((23/25),1), ((208501/1000000),(39353/100000)), ((724567/1000000),(107621/125000)), ((149469/500000),(252573/500000))]

def cuts6 : List Cut := [⟨19,5,true,(200329/250000)⟩, ⟨20,1,false,(103207/500000)⟩, ⟨20,3,true,(803427/1000000)⟩, ⟨21,2,true,(13123/31250)⟩, ⟨24,13,false,(252573/500000)⟩, ⟨0,0,true,(6501/31250)⟩, ⟨1,0,false,(217649/500000)⟩, ⟨1,1,true,(27441/200000)⟩, ⟨2,4,true,(27441/200000)⟩, ⟨4,6,true,(52771/250000)⟩, ⟨5,7,true,(121259/250000)⟩, ⟨6,13,true,(149469/500000)⟩, ⟨7,11,true,(208501/1000000)⟩, ⟨8,2,false,(18159/31250)⟩, ⟨8,11,false,(39353/100000)⟩, ⟨9,12,true,(724567/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((104757/500000),(27121/62500)), ((27441/200000),(25757/125000)), ((420211/1000000),(18159/31250)), ((402181/500000),(218529/250000)), ((27441/200000),(402871/1000000)), ((803427/1000000),(885269/1000000)), ((52771/250000),(818069/1000000)), ((121259/250000),(197593/250000)), ((610311/1000000),(87541/100000)), ((58717/62500),1), ((23/25),1), ((208501/1000000),(39353/100000)), ((724567/1000000),(21507/25000)), ((149469/500000),(252289/500000))]

def cuts7 : List Cut := [⟨9,13,false,(252289/500000)⟩, ⟨10,3,false,(218529/250000)⟩, ⟨10,4,false,(402871/1000000)⟩, ⟨10,8,true,(610311/1000000)⟩, ⟨10,9,true,(58717/62500)⟩, ⟨11,7,false,(197593/250000)⟩, ⟨13,6,false,(818069/1000000)⟩, ⟨14,8,false,(87541/100000)⟩, ⟨15,12,false,(21507/25000)⟩, ⟨16,5,false,(885269/1000000)⟩, ⟨19,5,true,(803427/1000000)⟩, ⟨20,1,false,(25757/125000)⟩, ⟨20,3,true,(402181/500000)⟩, ⟨21,2,true,(420211/1000000)⟩, ⟨0,0,true,(104757/500000)⟩, ⟨1,0,false,(27121/62500)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((104757/500000),(27121/62500)), ((137623/1000000),(25757/125000)), ((420211/1000000),(23203/40000)), ((402181/500000),(218487/250000)), ((137623/1000000),(400043/1000000)), ((803427/1000000),(885269/1000000)), ((109693/500000),(816953/1000000)), ((97537/200000),(394893/500000)), ((61299/100000),(87541/100000)), ((940467/1000000),1), ((23/25),1), ((13107/62500),(392907/1000000)), ((726679/1000000),(21507/25000)), ((150821/500000),(100613/200000))]

def cuts8 : List Cut := [⟨1,1,true,(137623/1000000)⟩, ⟨2,4,true,(137623/1000000)⟩, ⟨4,6,true,(109693/500000)⟩, ⟨5,7,true,(97537/200000)⟩, ⟨6,13,true,(150821/500000)⟩, ⟨7,11,true,(13107/62500)⟩, ⟨8,2,false,(23203/40000)⟩, ⟨8,11,false,(392907/1000000)⟩, ⟨9,12,true,(726679/1000000)⟩, ⟨9,13,false,(100613/200000)⟩, ⟨10,3,false,(218487/250000)⟩, ⟨10,4,false,(400043/1000000)⟩, ⟨10,8,true,(61299/100000)⟩, ⟨10,9,true,(940467/1000000)⟩, ⟨11,7,false,(394893/500000)⟩, ⟨13,6,false,(816953/1000000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((13137/62500),(108337/250000)), ((137813/1000000),(205903/1000000)), ((420331/1000000),(72451/125000)), ((50297/62500),(218487/250000)), ((137813/1000000),(400043/1000000)), ((402181/500000),(110627/125000)), ((111451/500000),(816953/1000000)), ((488799/1000000),(394893/500000)), ((61299/100000),(218793/250000)), ((940467/1000000),1), ((23/25),1), ((105141/500000),(392907/1000000)), ((726679/1000000),(85999/100000)), ((302779/1000000),(100613/200000))]

def cuts9 : List Cut := [⟨14,8,false,(218793/250000)⟩, ⟨15,12,false,(85999/100000)⟩, ⟨16,5,false,(110627/125000)⟩, ⟨19,5,true,(402181/500000)⟩, ⟨20,1,false,(205903/1000000)⟩, ⟨20,3,true,(50297/62500)⟩, ⟨21,2,true,(420331/1000000)⟩, ⟨0,0,true,(13137/62500)⟩, ⟨1,0,false,(108337/250000)⟩, ⟨1,1,true,(137813/1000000)⟩, ⟨2,4,true,(137813/1000000)⟩, ⟨4,6,true,(111451/500000)⟩, ⟨5,7,true,(488799/1000000)⟩, ⟨6,13,true,(302779/1000000)⟩, ⟨7,11,true,(105141/500000)⟩, ⟨8,2,false,(72451/125000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((13137/62500),(108337/250000)), ((137813/1000000),(205837/1000000)), ((420383/1000000),(72451/125000)), ((804929/1000000),(6991/8000)), ((137813/1000000),(79771/200000)), ((50297/62500),(442453/500000)), ((111451/500000),(408239/500000)), ((488799/1000000),(789533/1000000)), ((61413/100000),(875059/1000000)), ((188177/200000),1), ((23/25),1), ((105141/500000),(392639/1000000)), ((72757/100000),(429927/500000)), ((302779/1000000),(62803/125000))]

def cuts10 : List Cut := [⟨8,11,false,(392639/1000000)⟩, ⟨9,12,true,(72757/100000)⟩, ⟨9,13,false,(62803/125000)⟩, ⟨10,3,false,(6991/8000)⟩, ⟨10,4,false,(79771/200000)⟩, ⟨10,8,true,(61413/100000)⟩, ⟨10,9,true,(188177/200000)⟩, ⟨11,7,false,(789533/1000000)⟩, ⟨13,6,false,(408239/500000)⟩, ⟨14,8,false,(875059/1000000)⟩, ⟨15,12,false,(429927/500000)⟩, ⟨16,5,false,(442453/500000)⟩, ⟨19,5,true,(50297/62500)⟩, ⟨20,1,false,(205837/1000000)⟩, ⟨20,3,true,(804929/1000000)⟩, ⟨21,2,true,(420383/1000000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((26313/125000),(433093/1000000)), ((137899/1000000),(205837/1000000)), ((420383/1000000),(115879/200000)), ((804929/1000000),(873841/1000000)), ((137899/1000000),(39831/100000)), ((50297/62500),(442453/500000)), ((112197/500000),(408239/500000)), ((244661/500000),(789533/1000000)), ((76831/125000),(875059/1000000)), ((37643/40000),1), ((23/25),1), ((42109/200000),(392523/1000000)), ((45499/62500),(429927/500000)), ((303313/1000000),(50213/100000))]

def cuts11 : List Cut := [⟨0,0,true,(26313/125000)⟩, ⟨1,0,false,(433093/1000000)⟩, ⟨1,1,true,(137899/1000000)⟩, ⟨2,4,true,(137899/1000000)⟩, ⟨4,6,true,(112197/500000)⟩, ⟨5,7,true,(244661/500000)⟩, ⟨6,13,true,(303313/1000000)⟩, ⟨7,11,true,(42109/200000)⟩, ⟨8,2,false,(115879/200000)⟩, ⟨8,11,false,(392523/1000000)⟩, ⟨9,12,true,(45499/62500)⟩, ⟨9,13,false,(50213/100000)⟩, ⟨10,3,false,(873841/1000000)⟩, ⟨10,4,false,(39831/100000)⟩, ⟨10,8,true,(76831/125000)⟩, ⟨10,9,true,(37643/40000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((210647/1000000),(17319/40000)), ((137939/1000000),(102903/500000)), ((420407/1000000),(115879/200000)), ((80501/100000),(873841/1000000)), ((137939/1000000),(39831/100000)), ((804929/1000000),(110607/125000)), ((225093/1000000),(816257/1000000)), ((489563/1000000),(49339/62500)), ((76831/125000),(13672/15625)), ((37643/40000),1), ((23/25),1), ((42109/200000),(392523/1000000)), ((45499/62500),(53737/62500)), ((303559/1000000),(50213/100000))]

def cuts12 : List Cut := [⟨11,7,false,(49339/62500)⟩, ⟨13,6,false,(816257/1000000)⟩, ⟨14,8,false,(13672/15625)⟩, ⟨15,12,false,(53737/62500)⟩, ⟨16,5,false,(110607/125000)⟩, ⟨19,5,true,(804929/1000000)⟩, ⟨20,1,false,(102903/500000)⟩, ⟨20,3,true,(80501/100000)⟩, ⟨21,2,true,(420407/1000000)⟩, ⟨0,0,true,(210647/1000000)⟩, ⟨1,0,false,(17319/40000)⟩, ⟨1,1,true,(137939/1000000)⟩, ⟨2,4,true,(137939/1000000)⟩, ⟨4,6,true,(225093/1000000)⟩, ⟨5,7,true,(489563/1000000)⟩, ⟨6,13,true,(303559/1000000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((210647/1000000),(17319/40000)), ((137939/1000000),(205791/1000000)), ((420407/1000000),(579297/1000000)), ((80501/100000),(34953/40000)), ((137939/1000000),(398061/1000000)), ((80501/100000),(884833/1000000)), ((225093/1000000),(163231/200000)), ((489563/1000000),(789373/1000000)), ((307443/500000),(109373/125000)), ((470581/500000),1), ((23/25),1), ((105333/500000),(392469/1000000)), ((29127/40000),(859763/1000000)), ((303559/1000000),(100399/200000))]

def cuts13 : List Cut := [⟨7,11,true,(105333/500000)⟩, ⟨8,2,false,(579297/1000000)⟩, ⟨8,11,false,(392469/1000000)⟩, ⟨9,12,true,(29127/40000)⟩, ⟨9,13,false,(100399/200000)⟩, ⟨10,3,false,(34953/40000)⟩, ⟨10,4,false,(398061/1000000)⟩, ⟨10,8,true,(307443/500000)⟩, ⟨10,9,true,(470581/500000)⟩, ⟨11,7,false,(789373/1000000)⟩, ⟨13,6,false,(163231/200000)⟩, ⟨14,8,false,(109373/125000)⟩, ⟨15,12,false,(859763/1000000)⟩, ⟨16,5,false,(884833/1000000)⟩, ⟨19,5,true,(80501/100000)⟩, ⟨20,1,false,(205791/1000000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((210713/1000000),(432919/1000000)), ((137957/1000000),(205791/1000000)), ((210209/500000),(144813/250000)), ((805047/1000000),(436909/500000)), ((137957/1000000),(198973/500000)), ((80501/100000),(884833/1000000)), ((28177/125000),(163231/200000)), ((244837/500000),(789373/1000000)), ((307443/500000),(109373/125000)), ((470581/500000),1), ((23/25),1), ((210721/1000000),(98111/250000)), ((728263/1000000),(859763/1000000)), ((37959/125000),(125483/250000))]

def cuts14 : List Cut := [⟨20,3,true,(805047/1000000)⟩, ⟨21,2,true,(210209/500000)⟩, ⟨0,0,true,(210713/1000000)⟩, ⟨1,0,false,(432919/1000000)⟩, ⟨1,1,true,(137957/1000000)⟩, ⟨2,4,true,(137957/1000000)⟩, ⟨4,6,true,(28177/125000)⟩, ⟨5,7,true,(244837/500000)⟩, ⟨6,13,true,(37959/125000)⟩, ⟨7,11,true,(210721/1000000)⟩, ⟨8,2,false,(144813/250000)⟩, ⟨8,11,false,(98111/250000)⟩, ⟨9,12,true,(728263/1000000)⟩, ⟨9,13,false,(125483/250000)⟩, ⟨10,3,false,(436909/500000)⟩, ⟨10,4,false,(198973/500000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((210743/1000000),(86579/200000)), ((68983/500000),(41157/200000)), ((420423/1000000),(144813/250000)), ((100633/125000),(436909/500000)), ((68983/500000),(198973/500000)), ((805047/1000000),(442411/500000)), ((56391/250000),(204027/250000)), ((244837/500000),(789351/1000000)), ((122999/200000),(874973/1000000)), ((470601/500000),1), ((23/25),1), ((210721/1000000),(98111/250000)), ((728263/1000000),(3439/4000)), ((37959/125000),(125483/250000))]

def cuts15 : List Cut := [⟨10,8,true,(122999/200000)⟩, ⟨10,9,true,(470601/500000)⟩, ⟨11,7,false,(789351/1000000)⟩, ⟨13,6,false,(204027/250000)⟩, ⟨14,8,false,(874973/1000000)⟩, ⟨15,12,false,(3439/4000)⟩, ⟨16,5,false,(442411/500000)⟩, ⟨19,5,true,(805047/1000000)⟩, ⟨20,1,false,(41157/200000)⟩, ⟨20,3,true,(100633/125000)⟩, ⟨21,2,true,(420423/1000000)⟩, ⟨0,0,true,(210743/1000000)⟩, ⟨1,0,false,(86579/200000)⟩, ⟨1,1,true,(68983/500000)⟩, ⟨2,4,true,(68983/500000)⟩, ⟨4,6,true,(56391/250000)⟩]

theorem cuts15_checked : refineBox factors box14 cuts15 = some box15 := by
  decide +kernel

def box16 : Box := [((210743/1000000),(86579/200000)), ((68983/500000),(41157/200000)), ((420423/1000000),(579231/1000000)), ((100633/125000),(436907/500000)), ((68983/500000),(198947/500000)), ((805047/1000000),(884817/1000000)), ((56391/250000),(408043/500000)), ((19589/40000),(789339/1000000)), ((123009/200000),(109371/125000)), ((941221/1000000),1), ((23/25),1), ((210747/1000000),(392433/1000000)), ((728303/1000000),(859743/1000000)), ((75931/250000),(31369/62500))]

def cuts16 : List Cut := [⟨5,7,true,(19589/40000)⟩, ⟨6,13,true,(75931/250000)⟩, ⟨7,11,true,(210747/1000000)⟩, ⟨8,2,false,(579231/1000000)⟩, ⟨8,11,false,(392433/1000000)⟩, ⟨9,12,true,(728303/1000000)⟩, ⟨9,13,false,(31369/62500)⟩, ⟨10,3,false,(436907/500000)⟩, ⟨10,4,false,(198947/500000)⟩, ⟨10,8,true,(123009/200000)⟩, ⟨10,9,true,(941221/1000000)⟩, ⟨11,7,false,(789339/1000000)⟩, ⟨13,6,false,(408043/500000)⟩, ⟨14,8,false,(109371/125000)⟩, ⟨15,12,false,(859743/1000000)⟩, ⟨16,5,false,(884817/1000000)⟩]

theorem cuts16_checked : refineBox factors box15 cuts16 = some box16 := by
  decide +kernel

def box17 : Box := [((210757/1000000),(432881/1000000)), ((137969/1000000),(205781/1000000)), ((16817/40000),(579221/1000000)), ((50317/62500),(436907/500000)), ((137969/1000000),(198947/500000)), ((100633/125000),(884817/1000000)), ((112817/500000),(408043/500000)), ((122437/250000),(789339/1000000)), ((123009/200000),(109371/125000)), ((941221/1000000),1), ((23/25),1), ((210759/1000000),(392427/1000000)), ((364161/500000),(859743/1000000)), ((75937/250000),(501889/1000000))]

def cuts17 : List Cut := [⟨19,5,true,(100633/125000)⟩, ⟨20,1,false,(205781/1000000)⟩, ⟨20,3,true,(50317/62500)⟩, ⟨21,2,true,(16817/40000)⟩, ⟨0,0,true,(210757/1000000)⟩, ⟨1,0,false,(432881/1000000)⟩, ⟨1,1,true,(137969/1000000)⟩, ⟨2,4,true,(137969/1000000)⟩, ⟨4,6,true,(112817/500000)⟩, ⟨5,7,true,(122437/250000)⟩, ⟨6,13,true,(75937/250000)⟩, ⟨7,11,true,(210759/1000000)⟩, ⟨8,2,false,(579221/1000000)⟩, ⟨8,11,false,(392427/1000000)⟩, ⟨9,12,true,(364161/500000)⟩, ⟨9,13,false,(501889/1000000)⟩]

theorem cuts17_checked : refineBox factors box16 cuts17 = some box17 := by
  decide +kernel

def box18 : Box := [((210763/1000000),(432877/1000000)), ((137971/1000000),(10289/50000)), ((210213/500000),(579221/1000000)), ((32203/40000),(873813/1000000)), ((137969/1000000),(397869/1000000)), ((50317/62500),(176963/200000)), ((112817/500000),(816077/1000000)), ((122437/250000),(157867/200000)), ((153767/250000),(174993/200000)), ((941229/1000000),1), ((23/25),1), ((210759/1000000),(392427/1000000)), ((364161/500000),(42987/50000)), ((75937/250000),(501889/1000000))]

def cuts18 : List Cut := [⟨10,3,false,(873813/1000000)⟩, ⟨10,4,false,(397869/1000000)⟩, ⟨10,8,true,(153767/250000)⟩, ⟨10,9,true,(941229/1000000)⟩, ⟨11,7,false,(157867/200000)⟩, ⟨13,6,false,(816077/1000000)⟩, ⟨14,8,false,(174993/200000)⟩, ⟨15,12,false,(42987/50000)⟩, ⟨16,5,false,(176963/200000)⟩, ⟨19,5,true,(50317/62500)⟩, ⟨20,1,false,(10289/50000)⟩, ⟨20,3,true,(32203/40000)⟩, ⟨21,2,true,(210213/500000)⟩, ⟨0,0,true,(210763/1000000)⟩, ⟨1,0,false,(432877/1000000)⟩, ⟨1,1,true,(137971/1000000)⟩]

theorem cuts18_checked : refineBox factors box17 cuts18 = some box18 := by
  decide +kernel

def box19 : Box := [((210763/1000000),(432877/1000000)), ((137971/1000000),(10289/50000)), ((210213/500000),(579217/1000000)), ((32203/40000),(218453/250000)), ((137971/1000000),(397859/1000000)), ((50317/62500),(176963/200000)), ((3526/15625),(102009/125000)), ((489759/1000000),(789333/1000000)), ((615077/1000000),(218741/250000)), ((941233/1000000),1), ((23/25),1), ((52691/250000),(15697/40000)), ((72833/100000),(42987/50000)), ((303759/1000000),(501883/1000000))]

def cuts19 : List Cut := [⟨2,4,true,(137971/1000000)⟩, ⟨4,6,true,(3526/15625)⟩, ⟨5,7,true,(489759/1000000)⟩, ⟨6,13,true,(303759/1000000)⟩, ⟨7,11,true,(52691/250000)⟩, ⟨8,2,false,(579217/1000000)⟩, ⟨8,11,false,(15697/40000)⟩, ⟨9,12,true,(72833/100000)⟩, ⟨9,13,false,(501883/1000000)⟩, ⟨10,3,false,(218453/250000)⟩, ⟨10,4,false,(397859/1000000)⟩, ⟨10,8,true,(615077/1000000)⟩, ⟨10,9,true,(941233/1000000)⟩, ⟨11,7,false,(789333/1000000)⟩, ⟨13,6,false,(102009/125000)⟩, ⟨14,8,false,(218741/250000)⟩]

theorem cuts19_checked : refineBox factors box18 cuts19 = some box19 := by
  decide +kernel

def box20 : Box := [((105383/500000),(432873/1000000)), ((34493/250000),(205779/1000000)), ((420427/1000000),(115843/200000)), ((805077/1000000),(218453/250000)), ((34493/250000),(397859/1000000)), ((32203/40000),(442407/500000)), ((2821/12500),(102009/125000)), ((122441/250000),(789333/1000000)), ((615077/1000000),(218741/250000)), ((941233/1000000),1), ((23/25),1), ((210767/1000000),(49053/125000)), ((72833/100000),(859739/1000000)), ((75941/250000),(501883/1000000))]

def cuts20 : List Cut := [⟨15,12,false,(859739/1000000)⟩, ⟨16,5,false,(442407/500000)⟩, ⟨19,5,true,(32203/40000)⟩, ⟨20,1,false,(205779/1000000)⟩, ⟨20,3,true,(805077/1000000)⟩, ⟨21,2,true,(420427/1000000)⟩, ⟨0,0,true,(105383/500000)⟩, ⟨1,0,false,(432873/1000000)⟩, ⟨1,1,true,(34493/250000)⟩, ⟨2,4,true,(34493/250000)⟩, ⟨4,6,true,(2821/12500)⟩, ⟨5,7,true,(122441/250000)⟩, ⟨6,13,true,(75941/250000)⟩, ⟨7,11,true,(210767/1000000)⟩, ⟨8,2,false,(115843/200000)⟩, ⟨8,11,false,(49053/125000)⟩]

theorem cuts20_checked : refineBox factors box19 cuts20 = some box20 := by
  decide +kernel

def box21 : Box := [((13173/62500),(54109/125000)), ((34493/250000),(205779/1000000)), ((420427/1000000),(115843/200000)), ((402539/500000),(218453/250000)), ((34493/250000),(397853/1000000)), ((805077/1000000),(884813/1000000)), ((112843/500000),(81607/100000)), ((489767/1000000),(197333/250000)), ((615083/1000000),(218741/250000)), ((188247/200000),1), ((23/25),1), ((13173/62500),(49053/125000)), ((364167/500000),(859739/1000000)), ((303767/1000000),(501881/1000000))]

def cuts21 : List Cut := [⟨9,12,true,(364167/500000)⟩, ⟨9,13,false,(501881/1000000)⟩, ⟨10,4,false,(397853/1000000)⟩, ⟨10,8,true,(615083/1000000)⟩, ⟨10,9,true,(188247/200000)⟩, ⟨11,7,false,(197333/250000)⟩, ⟨13,6,false,(81607/100000)⟩, ⟨16,5,false,(884813/1000000)⟩, ⟨19,5,true,(805077/1000000)⟩, ⟨20,3,true,(402539/500000)⟩, ⟨0,0,true,(13173/62500)⟩, ⟨1,0,false,(54109/125000)⟩, ⟨4,6,true,(112843/500000)⟩, ⟨5,7,true,(489767/1000000)⟩, ⟨6,13,true,(303767/1000000)⟩, ⟨7,11,true,(13173/62500)⟩]

theorem cuts21_checked : refineBox factors box20 cuts21 = some box21 := by
  decide +kernel

def box22 : Box := [((13173/62500),(54109/125000)), ((34493/250000),(205779/1000000)), ((420427/1000000),(289607/500000)), ((402539/500000),(218453/250000)), ((34493/250000),(397851/1000000)), ((402539/500000),(884813/1000000)), ((225691/1000000),(204017/250000)), ((61221/125000),(789331/1000000)), ((123017/200000),(218741/250000)), ((235309/250000),1), ((23/25),1), ((13173/62500),(49053/125000)), ((728337/1000000),(429869/500000)), ((37971/125000),(501879/1000000))]

def cuts22 : List Cut := [⟨8,2,false,(289607/500000)⟩, ⟨9,12,true,(45521/62500)⟩, ⟨10,4,false,(397851/1000000)⟩, ⟨10,8,true,(123017/200000)⟩, ⟨10,9,true,(235309/250000)⟩, ⟨11,7,false,(789331/1000000)⟩, ⟨13,6,false,(816069/1000000)⟩, ⟨15,12,false,(429869/500000)⟩, ⟨19,5,true,(402539/500000)⟩, ⟨4,6,true,(22569/100000)⟩, ⟨5,7,true,(61221/125000)⟩, ⟨6,13,true,(37971/125000)⟩, ⟨9,12,true,(728337/1000000)⟩, ⟨9,13,false,(501879/1000000)⟩, ⟨13,6,false,(204017/250000)⟩, ⟨4,6,true,(225691/1000000)⟩]

theorem cuts22_checked : refineBox factors box21 cuts22 = some box22 := by
  decide +kernel

def refinedBox : Box := box22

theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : refinedBox.Holds z := by
  have hf := factors_nonneg p hs
  have hbase := p.initialBox_holds
  have hbox0 := refineBox_sound hbase hf cuts0_checked
  have hbox1 := refineBox_sound hbox0 hf cuts1_checked
  have hbox2 := refineBox_sound hbox1 hf cuts2_checked
  have hbox3 := refineBox_sound hbox2 hf cuts3_checked
  have hbox4 := refineBox_sound hbox3 hf cuts4_checked
  have hbox5 := refineBox_sound hbox4 hf cuts5_checked
  have hbox6 := refineBox_sound hbox5 hf cuts6_checked
  have hbox7 := refineBox_sound hbox6 hf cuts7_checked
  have hbox8 := refineBox_sound hbox7 hf cuts8_checked
  have hbox9 := refineBox_sound hbox8 hf cuts9_checked
  have hbox10 := refineBox_sound hbox9 hf cuts10_checked
  have hbox11 := refineBox_sound hbox10 hf cuts11_checked
  have hbox12 := refineBox_sound hbox11 hf cuts12_checked
  have hbox13 := refineBox_sound hbox12 hf cuts13_checked
  have hbox14 := refineBox_sound hbox13 hf cuts14_checked
  have hbox15 := refineBox_sound hbox14 hf cuts15_checked
  have hbox16 := refineBox_sound hbox15 hf cuts16_checked
  have hbox17 := refineBox_sound hbox16 hf cuts17_checked
  have hbox18 := refineBox_sound hbox17 hf cuts18_checked
  have hbox19 := refineBox_sound hbox18 hf cuts19_checked
  have hbox20 := refineBox_sound hbox19 hf cuts20_checked
  have hbox21 := refineBox_sound hbox20 hf cuts21_checked
  have hbox22 := refineBox_sound hbox21 hf cuts22_checked
  exact hbox22

def refinedStep0Signs : List SFact := Bracket.fact (0,5,6) false :: starting

theorem refinedStep0_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) refinedStep0Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 0) (V 5) (V 6) < 0
    have hne := p.area_ne 0 5 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 0) (V 5) (V 1) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 0 5 1 6 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((53633895459/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep1Signs : List SFact := Bracket.fact (7,8,0) false :: refinedStep0Signs

theorem refinedStep1_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep0Signs) : AllHold (SFact.Holds W) refinedStep1Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 0) < 0
    have hne := p.area_ne 7 8 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 0) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,0)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,0)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 0 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep2Signs : List SFact := Bracket.fact (7,8,2) false :: refinedStep1Signs

theorem refinedStep2_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep1Signs) : AllHold (SFact.Holds W) refinedStep2Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 2) < 0
    have hne := p.area_ne 7 8 2 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 2) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,2)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,2)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 2 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep3Signs : List SFact := Bracket.fact (7,8,3) false :: refinedStep2Signs

theorem refinedStep3_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep2Signs) : AllHold (SFact.Holds W) refinedStep3Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 3) < 0
    have hne := p.area_ne 7 8 3 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 3) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,3)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,3)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 3 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep4Signs : List SFact := Bracket.fact (7,8,5) false :: refinedStep3Signs

theorem refinedStep4_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep3Signs) : AllHold (SFact.Holds W) refinedStep4Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 5) < 0
    have hne := p.area_ne 7 8 5 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 5) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,5)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,5)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 5 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep5Signs : List SFact := Bracket.fact (7,8,1) false :: refinedStep4Signs

theorem refinedStep5_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep4Signs) : AllHold (SFact.Holds W) refinedStep5Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 1) < 0
    have hne := p.area_ne 7 8 1 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 1) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,1)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,1)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 1 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep6Signs : List SFact := Bracket.fact (7,8,9) false :: refinedStep5Signs

theorem refinedStep6_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep5Signs) : AllHold (SFact.Holds W) refinedStep6Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 9) < 0
    have hne := p.area_ne 7 8 9 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 9) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,9)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 9 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep7Signs : List SFact := Bracket.fact (7,9,0) false :: refinedStep6Signs

theorem refinedStep7_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep6Signs) : AllHold (SFact.Holds W) refinedStep7Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 0) < 0
    have hne := p.area_ne 7 9 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 0) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,0)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,0)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 0 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep8Signs : List SFact := Bracket.fact (7,9,2) false :: refinedStep7Signs

theorem refinedStep8_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep7Signs) : AllHold (SFact.Holds W) refinedStep8Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 2) < 0
    have hne := p.area_ne 7 9 2 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 2) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,2)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,2)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 2 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep9Signs : List SFact := Bracket.fact (7,9,3) false :: refinedStep8Signs

theorem refinedStep9_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep8Signs) : AllHold (SFact.Holds W) refinedStep9Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 3) < 0
    have hne := p.area_ne 7 9 3 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 3) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,3)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,3)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 3 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep10Signs : List SFact := Bracket.fact (7,9,5) false :: refinedStep9Signs

theorem refinedStep10_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep9Signs) : AllHold (SFact.Holds W) refinedStep10Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 5) < 0
    have hne := p.area_ne 7 9 5 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 5) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,5)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,5)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 5 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep11Signs : List SFact := Bracket.fact (7,9,1) false :: refinedStep10Signs

theorem refinedStep11_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep10Signs) : AllHold (SFact.Holds W) refinedStep11Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 1) < 0
    have hne := p.area_ne 7 9 1 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 1) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,1)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,1)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 1 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep12 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨4,2,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨8,0,2,6,9⟩, Bracket.fact (8,0,6) false),
    (⟨9,0,2,6,8⟩, Bracket.fact (9,0,6) false)]

def refinedStep12Signs : List SFact := (applyTrace refinedStep11Signs refinedStep12).getD []

theorem refinedStep12_checked : applyTrace refinedStep11Signs refinedStep12 = some refinedStep12Signs := by
  decide +kernel

def refinedStep13Signs : List SFact := Bracket.fact (0,4,6) true :: refinedStep12Signs

theorem refinedStep13_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep12Signs) : AllHold (SFact.Holds W) refinedStep13Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 0) (V 4) (V 6)
    have hne := p.area_ne 0 4 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 6) (V 0) (V 8) (V 4) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 4) (V 0) (V 6) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn)⟩
    have hl := p.two_cost 0 8 4 9 6 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 4) (x := 9) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((165761/250000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep14Signs : List SFact := Bracket.fact (7,8,6) false :: refinedStep13Signs

theorem refinedStep14_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep13Signs) : AllHold (SFact.Holds W) refinedStep14Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 6) < 0
    have hne := p.area_ne 7 8 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,6)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 6 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((13265531063/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep15Signs : List SFact := Bracket.fact (7,9,6) false :: refinedStep14Signs

theorem refinedStep15_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep14Signs) : AllHold (SFact.Holds W) refinedStep15Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 6) < 0
    have hne := p.area_ne 7 9 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,6)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 6 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((31712387113/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep16Signs : List SFact := Bracket.fact (3,7,6) true :: refinedStep15Signs

theorem refinedStep16_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep15Signs) : AllHold (SFact.Holds W) refinedStep16Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 3) (V 7) (V 6)
    have hne := p.area_ne 3 7 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 6) (V 3) (V 8) (V 7) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 7) (V 3) (V 6) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn)⟩
    have hl := p.two_cost 3 8 7 9 6 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((16829541333/31250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedSigns : List SFact := refinedStep16Signs

theorem refinedSigns_hold (p : Placement a h b c e f X)
    (hbox : refinedBox.Holds z)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) refinedSigns := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := refinedStep0_sound p hbox hs0
  have hs2 := refinedStep1_sound p hbox hs1
  have hs3 := refinedStep2_sound p hbox hs2
  have hs4 := refinedStep3_sound p hbox hs3
  have hs5 := refinedStep4_sound p hbox hs4
  have hs6 := refinedStep5_sound p hbox hs5
  have hs7 := refinedStep6_sound p hbox hs6
  have hs8 := refinedStep7_sound p hbox hs7
  have hs9 := refinedStep8_sound p hbox hs8
  have hs10 := refinedStep9_sound p hbox hs9
  have hs11 := refinedStep10_sound p hbox hs10
  have hs12 := refinedStep11_sound p hbox hs11
  have hs13 := applyTrace_sound hs12 refinedStep12_checked
  have hs14 := refinedStep13_sound p hbox hs13
  have hs15 := refinedStep14_sound p hbox hs14
  have hs16 := refinedStep15_sound p hbox hs15
  have hs17 := refinedStep16_sound p hbox hs16
  exact hs17

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpp
