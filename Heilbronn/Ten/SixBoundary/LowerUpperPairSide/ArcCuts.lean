module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Crossings
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RightCapCeilings
public import Heilbronn.Ten.Hulls.ThresholdCosts
public import Heilbronn.Ten.Hulls.TriangleSpread
public import Heilbronn.Ten.Hulls.EndpointCapacity

/-! The singleton and short-arc exclusions for the upper-point line. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open EightBoundary (sarea_nonneg_of_hull)

def corePairs : List (Fin 7 × Fin 7) :=
  [(0,4),(0,5),(0,3),(1,4),(1,5),(2,4),(2,5),(2,6),(4,6),(3,5),(3,6)]

def leftOfCap (u v i j : Fin 7) : Prop :=
  ∀ k, capLabels u v k = i ∨ capLabels u v k = j ∨ cyclic i j (capLabels u v k)

instance (u v i j : Fin 7) : Decidable (leftOfCap u v i j) := by unfold leftOfCap; infer_instance

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "V" => hull a h b c e f X
local notation "W" => cloud a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

private theorem Setting.crossing_in_triangle (S : Setting a h b c e f X) {u v i j k : Fin 7}
    (hc : Crosses V Q R u v) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hi : leftOfCap u v i j) (hj : leftOfCap u v j k) (hk : leftOfCap u v k i) :
    InTriangle Q (V i) (V j) (V k) ∧ InTriangle R (V i) (V j) (V k) := by
  obtain ⟨q₁,r₁⟩ := S.chord_of_crossing hc hij hi
  obtain ⟨q₂,r₂⟩ := S.chord_of_crossing hc hjk hj
  obtain ⟨q₃,r₃⟩ := S.chord_of_crossing hc hki hk
  exact ⟨⟨q₁,q₂,q₃⟩,⟨r₁,r₂,r₃⟩⟩

theorem Setting.two_in_small_triangle (S : Setting a h b c e f X) {i j k : Fin 7}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hQ : InTriangle Q (V i) (V j) (V k)) (hR : InTriangle R (V i) (V j) (V k))
    (hu : sarea (V i) (V j) (V k) < 347/500) : False := by
  have hv (t : Fin 7) : hullLabel t ≠ 7 ∧ hullLabel t ≠ 8 := by fin_cases t <;> decide
  have hi : Function.Injective hullLabel := by decide
  have hm : 93/2000 ≤ minTriangleArea ![V i,V j,V k,Q,R] :=
    min_sub S.cloud_clearance _ ![hullLabel i,hullLabel j,hullLabel k,7,8] (by decide)
      (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hi.ne hij,hi.ne hjk,hi.ne hik,
        (hv i).1,(hv i).2,(hv j).1,(hv j).2,(hv k).1,(hv k).2])
      (fun t => by fin_cases t <;> rfl)
  have h := ThresholdCosts.triangle_two (Or.inl hQ) (Or.inl hR) hm
  rw [abs_of_pos (inTri_pos hQ)] at h
  linarith only [h,hu]

private theorem Setting.below_HC (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    (hs : leftOfCap u v 2 6) : False := by
  have hside := (S.chord_of_crossing hc (by decide : (2 : Fin 7) ≠ 6) hs).1
  change 0 < sarea (c,0) (0,h) Q at hside
  rw [sarea_swap₁₂] at hside
  exact (not_lt_of_ge S.upperQ.1.le) (neg_pos.mp hside)

private theorem Setting.bc_pair (S : Setting a h b c e f X) (hc : Crosses V Q R 0 2) : False := by
  have hAB (i : Fin 4) (hi : i = 1 ∨ i = 2) : 0 < sarea (0,a) (b,0) (X i) := by
    rcases hi with rfl | rfl
    · exact S.upper_in_hull (Or.inl rfl) 0
    · exact S.upper_in_hull (Or.inr rfl) 0
  have hBC (i : Fin 4) (hi : i = 1 ∨ i = 2) : 0 < sarea (b,0) (c,0) (X i) := by
    rcases hi with rfl | rfl
    · exact S.upper_in_hull (Or.inl rfl) 1
    · exact S.upper_in_hull (Or.inr rfl) 1
  have ac (i : Fin 4) (hi : i = 1 ∨ i = 2) : 0 < sarea (0,a) (c,0) (X i) := by
    by_contra! hn
    have hV : InTriangle (X i) (0,a) (b,0) (c,0) := ⟨hAB i hi,hBC i hi,
      lt_of_le_of_ne (by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hn) (by
        rw [ne_comm,sarea_swap₁₂,neg_ne_zero]
        rcases hi with rfl | rfl
        · exact (S.hull_chord_ne (by decide : (0 : Fin 7) ≠ 2)).1
        · exact (S.hull_chord_ne (by decide : (0 : Fin 7) ≠ 2)).2)⟩
    have hl := QuadrilateralThree.chord_nonneg (L := (c,0)) (M := (0,h)) hV
      (S.cyclic_pos (i := 2) (j := 6) (k := 0) (by decide)).le
      (S.cyclic_pos (i := 2) (j := 6) (k := 1) (by decide)).le (by simp [sarea_self₁₃])
    rw [sarea_swap₁₂] at hl
    rcases hi with rfl | rfl
    · linarith only [hl,S.upperQ.1]
    · linarith only [hl,S.upperR.1]
  have hCS := S.chord_of_crossing hc (by decide : (2 : Fin 7) ≠ 3) (by decide : leftOfCap 0 2 2 3)
  have hSA := S.chord_of_crossing hc (by decide : (3 : Fin 7) ≠ 0) (by decide : leftOfCap 0 2 3 0)
  exact S.two_in_small_triangle (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    ⟨ac 1 (Or.inl rfl),hCS.1,hSA.1⟩ ⟨ac 2 (Or.inr rfl),hCS.2,hSA.2⟩ S.acs_ceiling

def rightContainer (b e : ℝ) : Set Point := {(1,e),(b,0),(1,0)}

theorem Setting.right_container (S : Setting a h b c e f X) :
    (c,0) ∈ convexHull ℝ (rightContainer b e) ∧ X 3 ∈ convexHull ℝ (rightContainer b e) := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  have hd : 0 < sarea (1,e) (b,0) (1,0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr (hbc.trans hc))]
  have hC : (c,0) ∈ convexHull ℝ (rightContainer b e) := mem_convexHull_of_sarea hd
    (by simp [sarea])
    (by unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hc.le)])
    (by unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hbc.le)])
  refine ⟨hC,convexHull_min ?_ (convex_convexHull ℝ _) (mem_convexHull_of_inTriangle S.right)⟩
  intro P hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp [rightContainer])
  · exact hC
  · exact subset_convexHull ℝ _ (by simp [rightContainer])

private theorem Setting.cs_pair (S : Setting a h b c e f X) (hc : Crosses V Q R 1 3) : False := by
  obtain ⟨ha,_,_,hb,hbc,hc',hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  obtain ⟨hC,hS⟩ := S.right_container
  have hs : Set.range (V ∘ capLabels 1 3) ⊆ convexHull ℝ (rightContainer b e) := by
    rintro T ⟨i,rfl⟩
    fin_cases i
    · exact subset_convexHull ℝ _ (by simp [Function.comp_apply,capLabels,hull,hullLabel,cloud,rightContainer])
    · exact hC
    · exact hS
    · exact subset_convexHull ℝ _ (by simp [Function.comp_apply,capLabels,hull,hullLabel,cloud,rightContainer])
  obtain ⟨hQ,hR⟩ := S.crossing_cap hc
  have hCap := convexHull_min hs (convex_convexHull ℝ (rightContainer b e))
  have hD : sarea (1,e) (b,0) (1,0) = e*(1-b) := by unfold sarea; ring
  have hd : 0 < sarea (1,e) (b,0) (1,0) := by rw [hD]; exact mul_pos he (sub_pos.mpr (hbc.trans hc'))
  have hu : sarea (1,e) (b,0) (1,0) ≤ (1-s)^2 := by
    rw [hD,pow_two]
    exact mul_le_mul S.ear_bounds.e_upper (sub_le_sub_left (show s ≤ b by
      linarith only [S.ear_bounds.b_floor]) _) (sub_nonneg.mpr (hbc.trans hc').le) (by norm_num)
  have hm : 93/2000 ≤ minTriangleArea ![(1,e),(b,0),(c,0),X 3,Q,R] :=
    min_sub S.cloud_clearance _ ![3,1,2,9,7,8] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  exact endpoint_six_small hd hu hC hS (hCap hQ) (hCap hR) hm

theorem Setting.hcf_spread (S : Setting a h b c e f X)
    (hQ : InTriangle Q (0,h) (c,0) (f,1)) (hR : InTriangle R (0,h) (c,0) (f,1))
    (hH : sarea (0,h) Q R < 0) (hC : 0 < sarea (c,0) Q R) (hF : 0 < sarea (f,1) Q R) : False := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,hbf,hfc⟩ := S.anchors
  let U := Q.1-R.1
  let D := Q.2-R.2
  have hA := S.area_ge 0 7 8 (by decide) (by decide) (by decide) S.upper_order.le
  have hF' := S.area_ge 4 7 8 (by decide) (by decide) (by decide) hF.le
  have hH' : s ≤ -sarea (0,h) Q R := by
    have h := S.area_abs 5 7 8 (by decide) (by decide) (by decide)
    exact (abs_of_neg hH) ▸ h
  change s ≤ sarea (0,a) Q R at hA
  change s ≤ sarea (f,1) Q R at hF'
  have hAd : sarea (0,a) Q R-sarea (0,h) Q R = (h-a)*U := by dsimp [U]; unfold sarea; ring
  have hFd : sarea (f,1) Q R-sarea (0,h) Q R = f*D-(1-h)*U := by dsimp [U,D]; unfold sarea; ring
  have hCd : sarea (c,0) Q R-sarea (f,1) Q R = U+(c-f)*D := by dsimp [U,D]; unfold sarea; ring
  have hU : 2*s ≤ (h-a)*U := by linarith only [hH',hA,hAd]
  have hu := pos_of_mul_pos_right ((by norm_num : 0 < 2*s).trans_le hU) (sub_nonneg.mpr hah.le)
  have hD : 0 < D := by
    apply pos_of_mul_pos_right (a := f)
    · linarith only [hH',hF',hFd,mul_nonneg (sub_nonneg.mpr hh.le) hu.le]
    · exact (hb.trans_le hbf).le
  have hcD : s+U ≤ sarea (c,0) Q R := by
    linarith only [hCd,hF',mul_nonneg (sub_nonneg.mpr hfc) hD.le]
  have hm : s/2 ≤ minTriangleArea ![(0,h),(c,0),(f,1),Q,R] := by
    have h := min_sub S.cloud_clearance ![(0,h),(c,0),(f,1),Q,R] ![5,2,4,7,8]
      (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
    norm_num at h ⊢
    exact h
  have hSpread := TriangleSpread.isolated_vertex (by norm_num : 0 < s) hQ hR hm hH hC hF
  have hL : 2*s/(1-s) ≤ U := by
    apply (div_le_iff₀ (by norm_num : 0 < 1-s)).2
    have h := mul_le_mul_of_nonneg_right (show h-a ≤ 1-s by linarith only [hh,S.ear_bounds.a_floor]) hu.le
    linarith only [hU,h]
  have hArea : sarea (0,h) (c,0) (f,1) ≤ c := by
    unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr hfc) (ha.trans hah).le]
  have hk : s ≤ (X 3).2 := by
    have h := mul_le_mul_of_nonneg_right (show c-b ≤ 1 by linarith only [hc,hb]) (S.free_open 3).2.2.1.le
    linarith only [h,S.ear_bounds.bcs]
  have hcU : c ≤ 1-s/(1-2*s) := by
    have h := mul_le_mul_of_nonneg_left (show e-(X 3).2 ≤ 1-2*s by
      linarith only [S.ear_bounds.e_upper,hk]) (sub_nonneg.mpr hc.le)
    nlinarith only [h,S.right_vertical_cost]
  linarith only [hSpread,hcD,hF',hL,hArea,hcU]

private theorem covered (u v : Fin 7) (h : u < v) :
    (u,v) ∈ corePairs ∨ (u,v) = (0,1) ∨ (u,v) = (0,6) ∨ (u,v) = (1,6) ∨
    (u,v) = (1,2) ∨ (u,v) = (2,3) ∨ (u,v) = (3,4) ∨ (u,v) = (4,5) ∨
    (u,v) = (5,6) ∨ (u,v) = (0,2) ∨ (u,v) = (1,3) := by
  revert u v
  decide +kernel

theorem Setting.crossing_in_core (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v) :
    (u,v) ∈ corePairs := by
  rcases covered u v hc.1 with hm | hc' | hc' | hc' | hc' | hc' | hc' | hc' | hc' | hc' | hc'
  · exact hm
  all_goals
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc'
    exfalso
  · exact S.below_HC hc (by decide)
  · exact S.below_HC hc (by decide)
  · exact S.below_HC hc (by decide)
  · obtain ⟨hq,hr⟩ := S.crossing_in_triangle (i := 1) (j := 2) (k := 3) hc
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine S.two_in_small_triangle (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide) hq hr ?_
    have he := S.right_cap_ceilings.1
    have hk : (X 3).2 ≤ e := (pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le
      S.right_vertical_cost) (sub_nonneg.mpr S.anchors.2.2.2.2.2.1.le)).le |> sub_nonneg.mp
    change sarea (b,0) (c,0) (X 3) < _
    unfold sarea at he ⊢
    nlinarith only [he,mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr S.anchors.2.2.2.2.1.le)]
  · have h := (S.chord_of_crossing hc (by decide : (4 : Fin 7) ≠ 2) (by decide : leftOfCap 2 3 4 2)).1
    change 0 < sarea (1,e) (c,0) Q at h
    rw [sarea_swap₁₂] at h
    exact (not_lt_of_ge S.upperQ.2.1.le) (neg_pos.mp h)
  · obtain ⟨hq,hr⟩ := S.crossing_in_triangle (i := 3) (j := 4) (k := 5) hc
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact S.two_in_small_triangle (i := 3) (j := 4) (k := 5)
      (by decide) (by decide) (by decide) hq hr S.right_cap_ceilings.2
  · obtain ⟨hq,hr⟩ := S.crossing_in_triangle (i := 4) (j := 5) (k := 6) hc
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine S.two_in_small_triangle (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide) hq hr ?_
    have he := S.ear_bounds.e_floor
    obtain ⟨_,_,_,_,_,hc',_,heh,_,hfc⟩ := S.anchors
    change sarea (1,e) (f,1) (0,h) < _
    unfold sarea
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr (hfc.trans hc'.le)) (sub_nonneg.mpr heh)]
  · have hl := S.chord_of_crossing hc (by decide : (2 : Fin 7) ≠ 5) (by decide : leftOfCap 5 6 2 5)
    exact S.hcf_spread ⟨S.upperQ.1,hl.1,S.upperQ.2.2.2⟩ ⟨S.upperR.1,hl.2,S.upperR.2.2.2⟩
      (hc.negative (i := 6) (by decide)) (hc.positive (i := 2) (by decide)) (hc.positive (i := 5) (by decide))
  · exact S.bc_pair hc
  · exact S.cs_pair hc

theorem Setting.exists_core_crossing (S : Setting a h b c e f X) :
    ∃ u v, (u,v) ∈ corePairs ∧ Crosses V Q R u v := by
  obtain ⟨u,v,hc⟩ := S.exists_crossing
  exact ⟨u,v,S.crossing_in_core hc,hc⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
