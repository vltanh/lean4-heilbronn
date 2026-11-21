module

public import Heilbronn.Ten.OneCorner.TopTriple.Setting
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.SignReplay
public import Heilbronn.Ten.Hulls.PentagonSupport
public import Heilbronn.Ten.Hulls.QuadrilateralSupport

/-! The top-hull words and the triangle area required by each word. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace Nine.QuadrilateralHull
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels)
open CentralPairSidePairTop (pluckerBad pluckerBad_sound)

local notation "s" => (93/1000 : ℝ)
local notation "K" => (149/20 : ℝ)
local notation "G" => (1457/250 : ℝ)

abbrev Bits := Bool × Bool × Bool × Bool

def orientedFacts (p : Bits) : List SFact :=
  [Bracket.fact (4,7,8) p.1,Bracket.fact (4,7,9) p.2.1,
   Bracket.fact (4,8,9) p.2.2.1,Bracket.fact (7,8,9) p.2.2.2]

def rayFacts : List SFact :=
  [Bracket.fact (3,4,7) false,Bracket.fact (3,4,8) false,Bracket.fact (3,4,9) false,
   Bracket.fact (3,7,8) true,Bracket.fact (3,7,9) true,Bracket.fact (3,8,9) true]

def consistent : Bits → Bool
  | (false,false,false,_) | (false,false,true,false) | (false,true,true,false) => true
  | (true,false,false,true) | (true,true,false,true) | (true,true,true,_) => true
  | _ => false

def badWitnesses : List Plucker :=
  [⟨8,3,4,7,9⟩,⟨4,3,7,8,9⟩,⟨7,3,4,8,9⟩]

private theorem check_words (b : Bits) :
    consistent b = true ∨ (badWitnesses.any (pluckerBad (rayFacts ++ orientedFacts b))) = true := by
  rcases b with ⟨b₁,b₂,b₃,b₄⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide +kernel

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

def WordHolds (p : Bits) (f : ℝ) (P Q R : Point) : Prop :=
  OrientHolds p.1 (sarea (f,1) P Q) ∧ OrientHolds p.2.1 (sarea (f,1) P R) ∧
    OrientHolds p.2.2.1 (sarea (f,1) Q R) ∧ OrientHolds p.2.2.2 (sarea P Q R)

theorem Frame.word_facts (S : Frame h c d f Y Z P Q R) {b : Bits}
    (hb : WordHolds b f P Q R) : AllHold (SFact.Holds V) (rayFacts ++ orientedFacts b) := by
  intro x hx
  simp only [rayFacts,orientedFacts,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro _ _ S.topP
  · exact Bracket.fact_intro _ _ S.topQ
  · exact Bracket.fact_intro _ _ S.topR
  · exact Bracket.fact_intro _ _ S.rayPQ
  · exact Bracket.fact_intro _ _ S.rayPR
  · exact Bracket.fact_intro _ _ S.rayQR
  · exact Bracket.fact_intro _ _ hb.1
  · exact Bracket.fact_intro _ _ hb.2.1
  · exact Bracket.fact_intro _ _ hb.2.2.1
  · exact Bracket.fact_intro _ _ hb.2.2.2

theorem Frame.exists_word (S : Frame h c d f Y Z P Q R) :
    ∃ b, WordHolds b f P Q R ∧ consistent b = true := by
  have orient {p : ℝ} (hn : p ≠ 0) : ∃ sg : Bool, OrientHolds sg p := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b₁,h₁⟩ := orient (S.domain.nonzero (a := 4) (b := 7) (c := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
  obtain ⟨b₂,h₂⟩ := orient (S.domain.nonzero (a := 4) (b := 7) (c := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
  obtain ⟨b₃,h₃⟩ := orient (S.domain.nonzero (a := 4) (b := 8) (c := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
  obtain ⟨b₄,h₄⟩ := orient (S.domain.nonzero (a := 7) (b := 8) (c := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide))
  let b : Bits := (b₁,b₂,b₃,b₄)
  have wb : WordHolds b f P Q R := ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨b,wb,?_⟩
  rcases check_words b with ok | bad
  · exact ok
  · obtain ⟨step,-,hstep⟩ := List.any_eq_true.mp bad
    exact (pluckerBad_sound (S.word_facts wb) hstep).elim

private theorem top_positive {T : Point} (hT : InCell h c d f T .top) : 0 < sarea D T F := by
  rw [sarea_swap₂₃ D F]
  exact neg_pos.mpr hT

private theorem top_triangle_upper {T : Point} (ha : C1Anchors h c d f) (hT : T ∈ unitSquare) :
    sarea D T F ≤ (1-d)*(1-f) := by
  have hd := ha.2.1.trans_lt ha.2.2.1
  have hf := ha.2.2.2.2.1.trans_lt ha.2.2.2.2.2
  have e : (1-d)*(1-f)-sarea D T F = (1-d)*(1-T.1)+(1-f)*(1-T.2) := by
    dsimp [sarea]
    ring
  linarith only [e,mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hT.2.1),
    mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hT.2.2.2)]

private theorem support_upper {A B : Point} (ha : C1Anchors h c d f)
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare)
    (a : 0 < sarea D A F) (b : 0 < sarea D B F) :
    let Δ := sarea D A F-sarea D A B
    0 < Δ ∧ sarea D A F*sarea D B F ≤ (1-d)*(1-f)*Δ := by
  let Δ := sarea D A F-sarea D A B
  have hd := ha.2.1.trans_lt ha.2.2.1
  have hf := ha.2.2.2.2.1.trans_lt ha.2.2.2.2.2
  have e : (1-d)*(1-f)*Δ-sarea D A F*sarea D B F =
      (1-f)*(1-B.2)*sarea D A F+(1-d)*(1-A.1)*sarea D B F := by
    dsimp [Δ,sarea]
    ring
  have bound : sarea D A F*sarea D B F ≤ (1-d)*(1-f)*Δ := by
    linarith only [e,mul_nonneg (mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hB.2.2.2)) a.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hA.2.1)) b.le]
  exact ⟨pos_of_mul_pos_right ((mul_pos a b).trans_le bound)
    (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hf.le)),bound⟩

theorem Frame.triangular_cost (S : Frame h c d f Y Z P Q R)
    (p : sarea F P Q < 0) (q : sarea F P R < 0) :
    K*s ≤ (1-d)*(1-f) := by
  have iq : InTriangle Q D P F :=
    ⟨S.rayPQ,by rw [sarea_swap₁₂ F P]; exact neg_pos.mpr p,
      by rw [← sarea_cycle F D Q]; exact top_positive S.topQ⟩
  have ir : InTriangle R D P F :=
    ⟨S.rayPR,by rw [sarea_swap₁₂ F P]; exact neg_pos.mpr q,
      by rw [← sarea_cycle F D R]; exact top_positive S.topR⟩
  have hsel := S.domain.selection [3,7,4,8,9] (by decide) (by decide) (by decide)
  have e : atLabels V [3,7,4,8,9] = ![D,P,F,Q,R] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hsel
  have hfloor := ThresholdCosts.triangle_two (Or.inl iq) (Or.inl ir) hsel
  rw [abs_of_pos (top_positive S.topP)] at hfloor
  exact (by norm_num : K*s ≤ 694/1000).trans (hfloor.trans (top_triangle_upper S.anchors (S.square 2)))

private theorem both_ears_or_one {A B : Point} (ha : C1Anchors h c d f)
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare)
    (a : 0 < sarea D A F) (b : 0 < sarea D B F)
    {k : ℝ}
    (ear_cost : k*s*(sarea F D B-sarea F A B) ≤ sarea F D A*sarea F D B) :
    k*s ≤ (1-d)*(1-f) := by
  obtain ⟨pos,upper⟩ := support_upper ha hA hB a b
  have e : sarea F D B-sarea F A B = sarea D A F-sarea D A B := by
    unfold sarea; ring
  have ha' := sarea_cycle F D A
  have hb' := sarea_cycle F D B
  have cost : k*s*(sarea D A F-sarea D A B) ≤ sarea D A F*sarea D B F := by
    rw [← e,ha',hb']
    exact ear_cost
  exact (le_of_mul_le_mul_right (cost.trans upper) pos)

private theorem ear_quad {A B : Point} (a : 0 < sarea D A F) (b : 0 < sarea D B F)
    (x : 0 < sarea D A B) (y : 0 < sarea F A B) : ConvexQuad F D A B := by
  refine ⟨?_,x,?_,?_⟩
  · rwa [← sarea_cycle F D A]
  · rw [sarea_cycle F A B]
    exact y
  · rwa [sarea_cycle D B F]

theorem Frame.single_ear_cost_mppm (S : Frame h c d f Y Z P Q R)
    (hFR : 0 < sarea F P R) (hPQR : sarea P Q R < 0) : K*s ≤ (1-d)*(1-f) := by
  have iq : InTriangle Q D P R :=
    ⟨S.rayPQ,by rw [sarea_swap₂₃ P Q R]; exact neg_pos.mpr hPQR,
      by rw [← sarea_cycle R D Q]; exact S.rayQR⟩
  have hsel := S.domain.selection [3,7,9,8] (by decide) (by decide) (by decide)
  have e : atLabels V [3,7,9,8] = ![D,P,R,Q] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hsel
  have floor := ThresholdCosts.triangle_one (Or.inl iq) hsel
  rw [abs_of_pos S.rayPR] at floor
  have other : s ≤ sarea F P R := S.area_floor 4 7 9 (positive := hFR)
  have a := top_positive S.topP
  have b := top_positive S.topR
  exact both_ears_or_one S.anchors (S.square 2) (S.square 4) a b
    (QuadrilateralSupport.one_opposite_support (by norm_num) (ear_quad a b S.rayPR hFR) (Or.inr ⟨other,floor⟩))

theorem Frame.single_ear_cost_ppmp (S : Frame h c d f Y Z P Q R)
    (hFPQ : 0 < sarea F P Q) (hFPR : 0 < sarea F P R)
    (hFQR : sarea F Q R < 0) (hPQR : 0 < sarea P Q R) : K*s ≤ (1-d)*(1-f) := by
  have ir : InTriangle R F P Q :=
    ⟨hFPR,hPQR,by rw [sarea_swap₁₂ F Q]; exact neg_pos.mpr hFQR⟩
  have hsel := S.domain.selection [4,7,8,9] (by decide) (by decide) (by decide)
  have e : atLabels V [4,7,8,9] = ![F,P,Q,R] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hsel
  have floor := ThresholdCosts.triangle_one (Or.inl ir) hsel
  rw [abs_of_pos hFPQ] at floor
  have other : s ≤ sarea D P Q := S.area_floor 3 7 8 (positive := S.rayPQ)
  have a := top_positive S.topP
  have b := top_positive S.topQ
  exact both_ears_or_one S.anchors (S.square 2) (S.square 3) a b
    (QuadrilateralSupport.one_opposite_support (by norm_num) (ear_quad a b S.rayPQ hFPQ) (Or.inl ⟨floor,other⟩))

theorem Frame.double_ear_impossible (S : Frame h c d f Y Z P Q R)
    (hFPQ : 0 < sarea F P Q) (hFPR : 0 < sarea F P R)
    (hFQR : 0 < sarea F Q R) (hPQR : sarea P Q R < 0) : False := by
  have iq : InTriangle Q D P R :=
    ⟨S.rayPQ,by rw [sarea_swap₂₃ P Q R]; exact neg_pos.mpr hPQR,
      by rw [← sarea_cycle R D Q]; exact S.rayQR⟩
  have iq' : InTriangle Q F P R :=
    ⟨hFPQ,by rw [sarea_swap₂₃ P Q R]; exact neg_pos.mpr hPQR,
      by rw [← sarea_cycle R F Q]; exact hFQR⟩
  have sel := S.domain.selection [3,7,9,8] (by decide) (by decide) (by decide)
  have sel' := S.domain.selection [4,7,9,8] (by decide) (by decide) (by decide)
  have e : atLabels V [3,7,9,8] = ![D,P,R,Q] := by
    funext i; fin_cases i <;> rfl
  have e' : atLabels V [4,7,9,8] = ![F,P,R,Q] := by
    funext i; fin_cases i <;> rfl
  rw [e] at sel
  rw [e'] at sel'
  have fp := ThresholdCosts.triangle_one (Or.inl iq) sel
  have fq := ThresholdCosts.triangle_one (Or.inl iq') sel'
  rw [abs_of_pos S.rayPR] at fp
  rw [abs_of_pos hFPR] at fq
  have a := top_positive S.topP
  have b := top_positive S.topR
  have ht := both_ears_or_one S.anchors (S.square 2) (S.square 4) a b
    (QuadrilateralSupport.both_opposite_support (by norm_num) (ear_quad a b S.rayPR hFPR) fq fp)
  have hf := S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2
  have area : (1-d)*(1-f) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [S.anchors.1] : 1-d ≤ 1) (sub_nonneg.mpr hf.le)).trans
      (by linarith only [S.anchors.2.2.2.1])
  norm_num at ht
  linarith only [ht,area]

theorem Frame.pentagon_impossible (S : Frame h c d f Y Z P Q R)
    (hFPQ : 0 < sarea F P Q) (hFPR : 0 < sarea F P R)
    (hFQR : 0 < sarea F Q R) (hPQR : 0 < sarea P Q R) : False := by
  have a := top_positive S.topP
  have b := top_positive S.topQ
  have c := top_positive S.topR
  have c₁ : 0 < sarea P Q F := (sarea_cycle F P Q).symm ▸ hFPQ
  have c₂ : 0 < sarea P R F := (sarea_cycle F P R).symm ▸ hFPR
  have c₃ : 0 < sarea Q R F := (sarea_cycle F Q R).symm ▸ hFQR
  have poly : IsConvexPolygon ![D,P,Q,R,F] := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [Fin.lt_def] at hij <;> norm_num [Fin.lt_def] at hjk
    all_goals
      first | exact S.rayPQ | exact S.rayPR | exact S.rayQR | exact a | exact b | exact c
            | exact c₁ | exact c₂ | exact c₃ | exact hPQR
  have hm : s/2 ≤ minTriangleArea ![D,P,Q,R,F] := by
    have h := S.top_selection
    linarith only [h]
  have support := PentagonSupport.product_bound (by norm_num : 0 < s) poly hm
  change 11*s*(sarea D P F-sarea D P R) ≤ sarea D P F*sarea D R F at support
  obtain ⟨pos,upper⟩ := support_upper S.anchors (S.square 2) (S.square 4) a c
  have h := le_of_mul_le_mul_right (support.trans upper) pos
  have hf := S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2
  have area : (1-d)*(1-f) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [S.anchors.1] : 1-d ≤ 1) (sub_nonneg.mpr hf.le)).trans
      (by linarith only [S.anchors.2.2.2.1])
  norm_num at h
  linarith only [h,area]

theorem Frame.top_cost (S : Frame h c d f Y Z P Q R) : G*s ≤ (1-d)*(1-f) := by
  let B : Point := (1,1)
  have ha := S.anchors
  have hd := ha.2.1.trans_lt ha.2.2.1
  have hf := ha.2.2.2.2.1.trans_lt ha.2.2.2.2.2
  have cap : ({D,F,B} : Set Point) = {F,D,B} := by
    ext T
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have hsel := S.domain.selection [4,3,7,8,9] (by decide) (by decide) (by decide)
  have e : atLabels V [4,3,7,8,9] = ![F,D,P,Q,R] := by
    funext i; fin_cases i <;> rfl
  rw [e] at hsel
  have hp := top_cap_mem ha (S.square 2) S.topP
  have hq := top_cap_mem ha (S.square 3) S.topQ
  have hr := top_cap_mem ha (S.square 4) S.topR
  rw [cap] at hp hq hr
  have floor := hsel.trans (Nine.TypeII.endpointTriangleTheorem F D B P Q R hp hq hr)
  have det : sarea F D B = (1-d)*(1-f) := by dsimp [B,sarea]; ring
  rw [triangleArea_eq,det,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hf.le))] at floor
  let M := 3+2*Real.sqrt 2
  have inv : M*Nine.TypeII.kEnd = 1 := by
    dsimp [M,Nine.TypeII.kEnd]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hM : 0 < M := by dsimp [M]; positivity
  have scaled := mul_le_mul_of_nonneg_left floor hM.le
  rw [← mul_assoc,inv,one_mul] at scaled
  have root : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  dsimp [M] at scaled
  linarith only [scaled,root]

end

end Heilbronn.Ten.OneCorner.TopTriple
