module

public import Heilbronn.Ten.OneCorner.TopTriple.Hull
public import Heilbronn.Ten.OneCorner.TopTriple.Chambers

/-! Polynomial bounds for the occupied top quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace TwoLowerSideTop
open Pentagon (atLabels)

section

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "s" => (93/1000 : ℝ)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Frame.top_ear_floors (S : Frame h c d f Y Z P Q R) (hFPQ : 0 < sarea F P Q) :
    s ≤ (P.2-d)*(P.1-Q.1) ∧ s ≤ (Q.2-P.2)*(Q.1-f) := by
  obtain ⟨hpq,hqp⟩ := S.top_pair_order hFPQ
  have hp : P ∈ unitSquare := S.square 2
  have hq : Q ∈ unitSquare := S.square 3
  have a : s ≤ sarea D P Q := S.area_floor 3 7 8 (positive := S.rayPQ)
  have b : s ≤ sarea F P Q := S.area_floor 4 7 8 (positive := hFPQ)
  have ea : sarea D P Q = (P.2-d)*(P.1-Q.1)-(1-P.1)*(Q.2-P.2) := by unfold sarea; ring
  have eb : sarea F P Q = (Q.2-P.2)*(Q.1-f)-(P.1-Q.1)*(1-Q.2) := by unfold sarea; ring
  exact ⟨by linarith only [a,ea,mul_nonneg (sub_nonneg.mpr hp.2.1) (sub_nonneg.mpr hqp.le)],
    by linarith only [b,eb,mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hq.2.2.2)]⟩

private theorem double_floor_of_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : s*s ≤ x*y) :
    2*s ≤ x+y := by
  by_contra! h
  have hs : 0 ≤ x+y := add_nonneg hx hy
  have a := mul_lt_mul_of_nonneg_of_pos h h.le hs (by norm_num : 0 < 2*s)
  nlinarith only [sq_nonneg (x-y),hm,a]

theorem Frame.top_extreme_budget (S : Frame h c d f Y Z P Q R) (hFPQ : 0 < sarea F P Q) :
    4*s ≤ (P.1-f)*(Q.2-d) := by
  obtain ⟨hpq,hqp⟩ := S.top_pair_order hFPQ
  obtain ⟨ha,hb⟩ := S.top_ear_floors hFPQ
  have hpx : d < P.2 := (TopPair.top_position S.anchors (S.square 2) S.topP).2
  have hqx : f < Q.1 := (TopPair.top_position S.anchors (S.square 3) S.topQ).1
  have hm := mul_le_mul ha hb (by norm_num : 0 ≤ s) ((by norm_num : 0 ≤ s).trans ha)
  have eq : ((P.1-Q.1)*(Q.2-P.2))*((P.2-d)*(Q.1-f)) =
      ((P.2-d)*(P.1-Q.1))*((Q.2-P.2)*(Q.1-f)) := by ring
  have hsum := double_floor_of_product
    (mul_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr hqp.le))
    (mul_nonneg (sub_nonneg.mpr hpx.le) (sub_nonneg.mpr hqx.le)) (eq ▸ hm)
  have e : (P.1-f)*(Q.2-d) = (P.2-d)*(P.1-Q.1)+(Q.2-P.2)*(Q.1-f) +
      ((P.1-Q.1)*(Q.2-P.2)+(P.2-d)*(Q.1-f)) := by ring
  linarith only [ha,hb,hsum,e]

theorem Frame.top_deficit_bounds (S : Frame h c d f Y Z P Q R) (hFPQ : 0 < sarea F P Q) :
    17029/10000 ≤ P.1+Q.2 ∧
      0 ≤ 3*(1-d)*(1-f)-5*(1-d)*(1-P.1)-5*(1-f)*(1-Q.2)-12*s := by
  let A := 1-d
  let B := 1-f
  let Ω := A*B
  let M := 1-s
  let u := A*(1-P.1)
  let v := B*(1-Q.2)
  let x := A*(P.1-Q.1)
  let y := B*(Q.2-P.2)
  let U := Ω-u-v
  have hp : P ∈ unitSquare := S.square 2
  have hq : Q ∈ unitSquare := S.square 3
  have hA : 0 < A := sub_pos.mpr (lt_of_le_of_lt S.anchors.2.1 S.anchors.2.2.1)
  have hB : 0 < B := sub_pos.mpr (lt_of_le_of_lt S.anchors.2.2.2.2.1 S.anchors.2.2.2.2.2)
  have hΩ : 0 < Ω := mul_pos hA hB
  obtain ⟨hd,hf,_,_⟩ := exterior_anchor_bounds S.anchors S.clearance
  have AM : A ≤ M := by dsimp [A,M]; linarith only [hd]
  have BM : B ≤ M := by dsimp [B,M]; linarith only [hf]
  have hM : 0 < M := by norm_num [M]
  have hmax : Ω ≤ M*M := mul_le_mul AM BM hB.le hM.le
  have h9 : Ω ≤ 9*s := hmax.trans (by norm_num [M])
  have hu : 0 ≤ u := mul_nonneg hA.le (sub_nonneg.mpr hp.2.1)
  have hv : 0 ≤ v := mul_nonneg hB.le (sub_nonneg.mpr hq.2.2.2)
  obtain ⟨hpq,hqp⟩ := S.top_pair_order hFPQ
  have hx : 0 < x := mul_pos hA (sub_pos.mpr hpq)
  have hy : 0 < y := mul_pos hB (sub_pos.mpr hqp)
  have ea : Ω*sarea D P Q = x*(Ω-y-v)-u*y := by
    dsimp [Ω,x,y,u,v,A,B,sarea]
    ring
  have eb : Ω*sarea F P Q = y*(Ω-x-u)-v*x := by
    dsimp [Ω,x,y,u,v,A,B,sarea]
    ring
  have ka : Ω*s ≤ Ω*sarea D P Q := mul_le_mul_of_nonneg_left (S.area_floor 3 7 8 (positive := S.rayPQ)) hΩ.le
  have kb : Ω*s ≤ Ω*sarea F P Q := mul_le_mul_of_nonneg_left (S.area_floor 4 7 8 (positive := hFPQ)) hΩ.le
  have km : ∃ z : ℝ, 0 < z ∧ Ω*s ≤ z*(U-z) := by
    rcases le_total x y with hxy | hyx
    · refine ⟨x,hx,?_⟩
      have eq : x*(U-x)-(x*(Ω-y-v)-u*y) = (y-x)*(x+u) := by dsimp [U]; ring
      linarith only [ka,ea,eq,mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.le hu)]
    · refine ⟨y,hy,?_⟩
      have eq : y*(U-y)-(y*(Ω-x-u)-v*x) = (x-y)*(y+v) := by dsimp [U]; ring
      linarith only [kb,eb,eq,mul_nonneg (sub_nonneg.mpr hyx) (add_nonneg hy.le hv)]
  obtain ⟨z,hz,hzQ⟩ := km
  have hU : 0 < U := by
    have hp := (mul_pos hΩ (by norm_num : 0 < s)).trans_le hzQ
    have hsub := pos_of_mul_pos_right hp hz.le
    linarith only [hsub,hz]
  have hUΩ : U ≤ Ω := by dsimp [U]; linarith only [hu,hv]
  have hquad : 4*s*Ω ≤ U*U := by nlinarith only [sq_nonneg (U-2*z),hzQ]
  have h4 : 4*s ≤ Ω := by
    apply le_of_mul_le_mul_right _ hΩ
    exact hquad.trans (mul_le_mul hUΩ hUΩ hU.le hΩ.le)
  constructor
  · by_contra! hb
    have e : M*U + A*(B*(1-Q.2))+B*(A*(1-P.1)) = M*Ω+(B-M)*u+(A-M)*v := by
      dsimp [U,Ω,u,v]
      ring
    have p : M*U ≤ Ω*((6099/10000 : ℝ)) := by
      have a := mul_le_mul_of_nonneg_right BM hu
      have b := mul_le_mul_of_nonneg_right AM hv
      have c := mul_le_mul_of_nonneg_left hb.le hΩ.le
      dsimp [M,Ω,u,v] at a b e c ⊢
      linarith only [a,b,c,e]
    have p₂ := mul_le_mul p p (mul_nonneg hM.le hU.le) (mul_nonneg hΩ.le (by norm_num : (0:ℝ) ≤ 6099/10000))
    have hquad' := mul_le_mul_of_nonneg_left hquad (mul_nonneg hM.le hM.le)
    have hmax' := mul_le_mul_of_nonneg_left hmax (show 0 ≤ (6099/10000 : ℝ)^2*Ω by positivity)
    have he : 4*s*(Ω*(M*M)) ≤ (6099/10000 : ℝ)^2*(Ω*(M*M)) := by
      linarith only [p₂,hquad',hmax']
    have contradiction := le_of_mul_le_mul_right he (mul_pos hΩ (mul_pos hM hM))
    norm_num at contradiction
  · have e := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h9)
    have hs : (2*Ω+12*s)*(2*Ω+12*s) ≤ (5*U)*(5*U) := by
      nlinarith only [e,hquad]
    have h5 : 2*Ω+12*s ≤ 5*U := by
      by_contra! hn
      have hpos : 0 < 2*Ω+12*s := by linarith only [hΩ]
      have hlt := mul_lt_mul_of_nonneg_of_pos hn hn.le (mul_nonneg (by norm_num) hU.le) hpos
      exact (not_lt_of_ge hs) hlt
    dsimp [U,Ω,u,v,A,B] at h5
    linarith only [h5]

private theorem top_occupied_factors {X : Point} (hx : X ∈ unitSquare)
    (hm : s ≤ sarea D X R) (hn : s ≤ sarea X F R) (ho : s ≤ sarea F D R)
    (hd : 0 < 1-d) (hf : 0 < 1-f) (hr : R ∈ unitSquare) :
    3*s ≤ (X.1-f)*(X.2-d) ∧
      s*((1-f)+(1-X.1)) ≤ (1-R.1)*sarea D X F ∧
      s*((1-d)+(1-X.2)) ≤ (1-R.2)*sarea D X F ∧
      s ≤ (1-d)*(1-R.1) ∧ s ≤ (1-f)*(1-R.2) := by
  have k₀ : (X.1-f)*(X.2-d) = sarea D X F+(1-X.1)*(1-X.2) := by unfold sarea; ring
  have k₁ : (1-R.1)*sarea D X F = (1-f)*sarea D X R+(1-X.1)*sarea F D R := by
    unfold sarea
    ring
  have k₂ : (1-R.2)*sarea D X F = (1-d)*sarea X F R+(1-X.2)*sarea F D R := by
    unfold sarea
    ring
  have hx₀ := sub_nonneg.mpr hx.2.1
  have hx₁ := sub_nonneg.mpr hx.2.2.2
  have floor : 3*s ≤ (X.1-f)*(X.2-d) := by
    linarith only [k₀,hm,hn,ho,sarea_add_sarea_add_sarea D X F R,mul_nonneg hx₀ hx₁]
  have bx : s*((1-f)+(1-X.1)) ≤ (1-R.1)*sarea D X F := by
    linarith only [k₁,mul_le_mul_of_nonneg_left hm hf.le,mul_le_mul_of_nonneg_left ho hx₀]
  have by' : s*((1-d)+(1-X.2)) ≤ (1-R.2)*sarea D X F := by
    linarith only [k₂,mul_le_mul_of_nonneg_left hn hd.le,mul_le_mul_of_nonneg_left ho hx₁]
  have cap : sarea D X F ≤ (1-d)*(1-f) := by
    have e : sarea D X F = (1-f)*(X.2-d)-(1-X.1)*(1-d) := by unfold sarea; ring
    have a := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hx.2.2.2 d) hf.le
    linarith only [e,a,mul_nonneg hx₀ hd.le]
  have dx : s ≤ (1-d)*(1-R.1) := by
    apply le_of_mul_le_mul_right _ hf
    have a := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hr.2.1)
    linarith only [a,bx,mul_nonneg (by norm_num : 0 ≤ s) hx₀]
  have dy : s ≤ (1-f)*(1-R.2) := by
    apply le_of_mul_le_mul_right _ hd
    have a := mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hr.2.2.2)
    linarith only [a,by',mul_nonneg (by norm_num : 0 ≤ s) hx₁]
  exact ⟨floor,bx,by',dx,dy⟩

theorem Frame.top_occupied_p (S : Frame h c d f Y Z P Q R) (hw : WordHolds Chamber.pmmp.bits f P Q R) :
    3*s ≤ (P.1-f)*(P.2-d) ∧
      s*((1-f)+(1-P.1)) ≤ (1-R.1)*sarea D P F ∧
      s*((1-d)+(1-P.2)) ≤ (1-R.2)*sarea D P F ∧
      s ≤ (1-d)*(1-R.1) ∧ s ≤ (1-f)*(1-R.2) :=
  top_occupied_factors (S.square 2)
    (S.area_floor 3 7 9 (positive := (S.inner_pmmp hw).1.1))
    (S.area_floor 7 4 9 (positive := (S.inner_pmmp hw).1.2.1))
    (S.area_floor 4 3 9 (positive := (S.inner_pmmp hw).1.2.2))
    (sub_pos.mpr (lt_of_le_of_lt S.anchors.2.1 S.anchors.2.2.1))
    (sub_pos.mpr (lt_of_le_of_lt S.anchors.2.2.2.2.1 S.anchors.2.2.2.2.2)) (S.square 4)

theorem Frame.top_occupied_q (S : Frame h c d f Y Z P Q R) (hw : WordHolds Chamber.pmmp.bits f P Q R) :
    3*s ≤ (Q.1-f)*(Q.2-d) ∧
      s*((1-f)+(1-Q.1)) ≤ (1-R.1)*sarea D Q F ∧
      s*((1-d)+(1-Q.2)) ≤ (1-R.2)*sarea D Q F ∧
      s ≤ (1-d)*(1-R.1) ∧ s ≤ (1-f)*(1-R.2) :=
  top_occupied_factors (S.square 3)
    (S.area_floor 3 8 9 (positive := (S.inner_pmmp hw).2.1))
    (S.area_floor 8 4 9 (positive := (S.inner_pmmp hw).2.2.1))
    (S.area_floor 4 3 9 (positive := (S.inner_pmmp hw).2.2.2))
    (sub_pos.mpr (lt_of_le_of_lt S.anchors.2.1 S.anchors.2.2.1))
    (sub_pos.mpr (lt_of_le_of_lt S.anchors.2.2.2.2.1 S.anchors.2.2.2.2.2)) (S.square 4)

theorem Frame.top_last_budget (S : Frame h c d f Y Z P Q R) :
    s ≤ (R.1-f)*(R.2-d) := by
  have hr : R ∈ unitSquare := S.square 4
  have area : s ≤ sarea D R F := S.area_floor 3 9 4 (positive := by
    change 0 < sarea D R F
    rw [sarea_swap₂₃ D F]
    exact neg_pos.mpr S.topR)
  have eq : (R.1-f)*(R.2-d) = sarea D R F + (1-R.1)*(1-R.2) := by unfold sarea; ring
  linarith only [area,eq,mul_nonneg (sub_nonneg.mpr hr.2.1) (sub_nonneg.mpr hr.2.2.2)]

end
end Heilbronn.Ten.OneCorner.TopTriple
