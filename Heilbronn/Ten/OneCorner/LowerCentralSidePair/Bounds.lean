module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Setting
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Box

/-! The exact closed coordinate box and the side-pair area ceilings. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint Endpoints Box)
open Nine.QuadrilateralHull (InQuad)

local notation "s" => (93/1000 : ℝ)
local notation "rho" => (347/500 : ℝ)
local notation "a" => (907/1000 : ℝ)
local notation "b" => (127/200 : ℝ)
local notation "t₀" => (93/635 : ℝ)
local notation "t₁" => (374947/721000 : ℝ)
local notation "r₀" => (169/200 : ℝ)
local notation "lam" => (11/50 : ℝ)
local notation "mu" => (14/25 : ℝ)

def boundsList : List (ℚ × ℚ) :=
  [(347/500,1),(279/1000,127/200),(347/500,907/1000),(93/1000,127/200),
    (93/1000,449/1000),(93/635,449/635),(93/1000,907/1000),(93/635,907/1000),
    (93/1000,907/1000),(93/635,907/1000),(169/200,1),(93/635,374947/721000),
    (28107/50000,9197/10000),(587059/3175000,22434933/36050000)]

def bounds : Endpoints := fun i => boundsList[i]?.getD (0,1)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "U" => sarea (1,d) (c,0) Q

theorem Core.signed (S : Core h c d f Y Z P Q R) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hp : 0 < sarea (V i.val) (V j.val) (V k.val)) :
    s ≤ sarea (V i.val) (V j.val) (V k.val) :=
  signed_clearance S.min_physical i j k hij hjk hik hp

theorem Core.coord_clearance (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ h*(![Y,Z,P,Q,R] i).1 ∧ s ≤ c*(![Y,Z,P,Q,R] i).2 :=
  OneCorner.coord_clearance S.anchors S.square S.clearance i

theorem Core.anchor_bounds (S : Core h c d f Y Z P Q R) :
    rho ≤ d ∧ d ≤ a ∧ c ≤ b ∧ s ≤ f := by
  have ha := exterior_anchor_bounds S.anchors S.clearance
  have hr : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hlow : rho ≤ d := by linarith only [hr,S.sideCost]
  have hhigh : d ≤ a := by linarith only [ha.2.2.1]
  have hc₀ := (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
  have hc₁ := S.anchors.2.2.2.2.2.le
  have hp := mul_le_mul_of_nonneg_right hhigh (mul_nonneg hc₀ (sub_nonneg.mpr hc₁))
  have hpoly : s*(1+2*c) ≤ a*c*(1-c) := by nlinarith only [hp,S.contactProduct]
  refine ⟨hlow,hhigh,?_ ,ha.2.1⟩
  by_contra! hc
  nlinarith only [hpoly,sq_nonneg (c-b),hc]

theorem Core.lower_box (S : Core h c d f Y Z P Q R) : 3*s ≤ h*c ∧
    s ≤ Y.1 ∧ Y.1 ≤ 449/1000 ∧ t₀ ≤ Y.2 ∧ Y.2 ≤ 449/635 := by
  have hy : InTriangle Y (0,0) (c,0) (0,h) := S.lower
  have H₁ := S.signed 0 2 5 (by decide) (by decide) (by decide) hy.1
  have H₂ := S.signed 2 1 5 (by decide) (by decide) (by decide) hy.2.1
  have H₃ := S.signed 1 0 5 (by decide) (by decide) (by decide) hy.2.2
  change s ≤ sarea (0,0) (c,0) Y at H₁
  change s ≤ sarea (c,0) (0,h) Y at H₂
  change s ≤ sarea (0,h) (0,0) Y at H₃
  have hyS : Y ∈ unitSquare := S.square 0
  have hh := S.anchors.2.2.1.le
  have hc := S.anchor_bounds.2.2.1
  unfold sarea at H₁ H₂ H₃
  refine ⟨by linarith only [H₁,H₂,H₃],?_,?_,?_,?_⟩
  · nlinarith only [H₃,mul_le_mul_of_nonneg_right hh hyS.1]
  · have hp : 2*s ≤ h*(c-Y.1) := by linarith only [H₁,H₂]
    have hpos := nonneg_of_mul_nonneg_right (by linarith only [hp] : 0 ≤ h*(c-Y.1))
      (S.anchors.1.trans_le S.anchors.2.1)
    nlinarith only [hc,hp,mul_le_mul_of_nonneg_right hh hpos]
  · nlinarith only [H₁,mul_le_mul_of_nonneg_right hc hyS.2.2.1]
  · have hp : 2*s ≤ c*(h-Y.2) := by linarith only [H₂,H₃]
    have hpos := nonneg_of_mul_nonneg_right (by linarith only [hp] : 0 ≤ c*(h-Y.2))
      (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1)
    nlinarith only [hh,hp,mul_le_mul_of_nonneg_right hc hpos]

private theorem central_box (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 1 ∨ i = 2) (hT : InCell h c d f (![Y,Z,P,Q,R] i) .central) :
    s ≤ (![Y,Z,P,Q,R] i).1 ∧ (![Y,Z,P,Q,R] i).1 ≤ a ∧
      t₀ ≤ (![Y,Z,P,Q,R] i).2 ∧ (![Y,Z,P,Q,R] i).2 ≤ a := by
  let j : Fin 10 := ⟨5+i.val, by omega⟩
  have he : V j.val = ![Y,Z,P,Q,R] i := by rcases hi with rfl | rfl <;> rfl
  have ht : InQuad (V j.val) (0,h) (c,0) (1,d) (f,1) := he ▸ hT
  have hm₁ := S.signed 2 3 j (by decide) (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega) ht.2.1
  have hm₂ := S.signed 3 4 j (by decide) (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega) ht.2.2.1
  have hm₃ := S.signed 4 1 j (by decide) (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega)
    (by intro e; have hv := congrArg Fin.val e; dsimp [j] at hv; omega) ht.2.2.2
  rw [sarea_swap₁₂] at hm₃
  have cap := SidePairOppositeCentral.central_caps S.anchors (S.square_physical j) hm₁ hm₂ hm₃
  have hc := S.coord_clearance i
  have hs := S.square i
  have hh := S.anchors.2.2.1.le
  refine ⟨?_,he ▸ cap.1,?_,he ▸ cap.2⟩
  · nlinarith only [hc.1,mul_le_mul_of_nonneg_right hh hs.1]
  · nlinarith only [hc.2,mul_le_mul_of_nonneg_right S.anchor_bounds.2.2.1 hs.2.2.1]

set_option maxHeartbeats 800000 in
theorem Core.side_bounds (S : Core h c d f Y Z P Q R) :
    r₀ ≤ Q.1 ∧ t₀ ≤ Q.2 ∧ Q.2 ≤ t₁ ∧ c*Q.2 < 2*s ∧ U < 21/50 := by
  have hd := S.anchor_bounds.2.1
  have hc := S.anchor_bounds.2.2.1
  have hc₀ := (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
  have hcd := S.anchors.1.le
  have hx : Q ∈ unitSquare := S.square 3
  have hq : s ≤ c*Q.2 := (S.coord_clearance 3).2
  have H₁ : U = d*(Q.1-c)-(1-c)*Q.2 := by unfold sarea; ring
  have hc₁ : 0 ≤ 1-c := sub_nonneg.mpr S.anchors.2.2.2.2.2.le
  have ho := S.outerCost
  have hx1 : 0 ≤ Q.1-c := by
    have hp := mul_nonneg hc₁ hx.2.2.1
    have hh : 0 ≤ d*(Q.1-c) := by linarith only [hp,ho,H₁]
    exact nonneg_of_mul_nonneg_right hh S.anchors.1
  have hu : U ≤ (1-c)*(a-Q.2) := by
    nlinarith only [H₁,mul_le_mul_of_nonneg_left hx.2.1 hcd,
      mul_le_mul_of_nonneg_left hd hc₁]
  have hy : 0 ≤ a-Q.2 := nonneg_of_mul_nonneg_right (by linarith only [ho,hu] : 0 ≤ (1-c)*(a-Q.2))
    (sub_pos.mpr S.anchors.2.2.2.2.2)
  have clf : 3*s ≤ c := by
    nlinarith only [S.lower_box.1,mul_le_mul_of_nonneg_right S.anchors.2.2.1.le hc₀]
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! hs
    have hm := mul_le_mul_of_nonneg_right ho hc₀
    have hm' := mul_le_mul_of_nonneg_left hq hc₁
    have hbound : d*c*(Q.1-c) ≤ a*c*(r₀-c) := by
      have L := mul_le_mul_of_nonneg_right hd (mul_nonneg hc₀ hx1)
      have R := mul_le_mul_of_nonneg_left hs.le (by positivity : 0 ≤ a*c)
      nlinarith only [L,R]
    nlinarith only [hm,hm',hbound,congrArg (fun t => t*c) H₁,
      sq_nonneg (c-(907/1000*(169/200)-2*(93/1000))/(2*(907/1000)))]
  · nlinarith only [hq,mul_le_mul_of_nonneg_right hc hx.2.2.1]
  · nlinarith only [hu,ho,mul_le_mul_of_nonneg_right clf hy]
  · by_contra! hb
    have hm := mul_le_mul_of_nonneg_right hu hc₀
    have hm' := mul_le_mul_of_nonneg_right ho hc₀
    have hm'' := mul_le_mul_of_nonneg_left hb hc₁
    nlinarith only [hm,hm',hm'',sq_nonneg (c-407/907)]
  · by_contra! hb
    have hm := mul_le_mul_of_nonneg_right hu hc₀
    have hm' := mul_le_mul_of_nonneg_right hb hc₀
    have hm'' := mul_le_mul_of_nonneg_left hq hc₁
    nlinarith only [hm,hm',hm'',sq_nonneg (c-290/907)]

/-- The three fan coordinates of the inner right point retain a fixed mass at each vertex. -/
theorem Core.inner_bounds (S : Core h c d f Y Z P Q R) :
    28107/50000 ≤ R.1 ∧ R.1 ≤ 9197/10000 ∧
      587059/3175000 ≤ R.2 ∧ R.2 ≤ 22434933/36050000 := by
  let A := sarea (c,0) Q R
  let B := sarea Q (1,d) R
  let C := sarea (1,d) (c,0) R
  have hA : s ≤ A := S.signed 2 8 9 (by decide) (by decide) (by decide) S.innerC.2.1
  have hB : s ≤ B := S.signed 8 3 9 (by decide) (by decide) (by decide) S.innerC.2.2
  have hC : s ≤ C := S.signed 3 2 9 (by decide) (by decide) (by decide) S.innerC.1
  have hs : A+B+C = U := by
    dsimp [A,B,C]
    linarith only [sarea_add_sarea_add_sarea (1,d) (c,0) Q R]
  have h1 : U*R.1 = B*c+C*Q.1+A := by dsimp [A,B,C,sarea]; ring
  have h2 : U*R.2 = C*Q.2+A*d := by dsimp [A,C,sarea]; ring
  have hu := S.side_bounds.2.2.2.2
  have hw (W : ℝ) (hW : s ≤ W) : 0 ≤ W-lam*U := by linarith only [hu,hW]
  have h₁ := hw A hA
  have h₂ := hw B hB
  have h₃ := hw C hC
  have hU : 0 < U := by linarith only [S.outerCost]
  have hc : 3*s ≤ c := by
    nlinarith only [S.lower_box.1,
      mul_le_mul_of_nonneg_right S.anchors.2.2.1.le (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]
  have d0 := S.anchor_bounds.1
  have d1 := S.anchor_bounds.2.1
  have c1 := S.anchor_bounds.2.2.1
  have ⟨q0,qy0,qy1,_,_⟩ := S.side_bounds
  have q1 : Q.1 ≤ 1 := (S.square 3).2.1
  have L (x l : ℝ) (h : U*l ≤ U*x) := le_of_mul_le_mul_left h hU
  have X (x y : ℝ) (h : x ≤ y) := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : 0 ≤ lam) hU.le)
  refine ⟨L _ _ ?_, L _ _ ?_, L _ _ ?_, L _ _ ?_⟩
  · nlinarith only [hs,h1,X (3*s) c hc,X r₀ Q.1 q0,
      mul_nonneg h₁ (by norm_num : 0 ≤ 1-3*s),
      mul_nonneg h₂ (sub_nonneg.mpr hc),
      mul_nonneg h₃ (sub_nonneg.mpr (show 3*s ≤ Q.1 by linarith only [q0]))]
  · nlinarith only [hs,h1,X c b c1,X Q.1 1 q1,
      mul_nonneg h₂ (sub_nonneg.mpr S.anchors.2.2.2.2.2.le),mul_nonneg h₃ (sub_nonneg.mpr q1)]
  · nlinarith only [h2,X t₀ Q.2 qy0,X rho d d0,
      mul_nonneg h₁ S.anchors.1.le,
      mul_nonneg h₃ (show 0 ≤ Q.2 from (S.square 3).2.2.1)]
  · have hdq : Q.2 ≤ a := by linarith only [qy1]
    nlinarith only [hs,h2,X Q.2 t₁ qy1,X d a d1,
      mul_nonneg h₂ (by norm_num : 0 ≤ a),
      mul_nonneg h₁ (sub_nonneg.mpr d1),mul_nonneg h₃ (sub_nonneg.mpr hdq)]

set_option maxHeartbeats 1000000 in
theorem Core.base_box (S : Core h c d f Y Z P Q R) : Box bounds z := by
  obtain ⟨hd₀,hd₁,hc₁,hf₀⟩ := S.anchor_bounds
  have hh₀ := hd₀.trans S.anchors.2.1
  have hh₁ := S.anchors.2.2.1.le
  have hf₁ := S.anchors.2.2.2.2.1.trans hc₁
  have hc₀ : 3*s ≤ c := by
    nlinarith only [S.lower_box.1,
      mul_le_mul_of_nonneg_right hh₁ (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]
  obtain ⟨_,y₀,y₁,y₂,y₃⟩ := S.lower_box
  obtain ⟨z₀,z₁,z₂,z₃⟩ := central_box S 1 (Or.inl rfl) S.centralZ
  obtain ⟨p₀,p₁,p₂,p₃⟩ := central_box S 2 (Or.inr rfl) S.centralP
  obtain ⟨q₀,q₂,q₃,_,_⟩ := S.side_bounds
  have q₁ : Q.1 ≤ 1 := (S.square 3).2.1
  obtain ⟨r₁,r₂,r₃,r₄⟩ := S.inner_bounds
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [bounds,boundsList,coordinates] at *
  · exact ⟨hh₀,hh₁⟩
  · exact ⟨hc₀,hc₁⟩
  · exact ⟨hd₀,hd₁⟩
  · exact ⟨hf₀,hf₁⟩
  · exact ⟨y₀,y₁⟩
  · exact ⟨y₂,y₃⟩
  · exact ⟨z₀,z₁⟩
  · exact ⟨z₂,z₃⟩
  · exact ⟨p₀,p₁⟩
  · exact ⟨p₂,p₃⟩
  · exact ⟨q₀,q₁⟩
  · exact ⟨q₂,q₃⟩
  · exact ⟨r₁,r₂⟩
  · exact ⟨r₃,r₄⟩

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
