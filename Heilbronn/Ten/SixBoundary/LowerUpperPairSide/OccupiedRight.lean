module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionCuts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCuts

/-! The five-point bound in the virtual right corner. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open OneCorner.Pentagon (atLabels)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => pointAt a h b c e f X
local notation "s" => (93/1000 : ℝ)

theorem Setting.occupied_right_cost (S : Setting a h b c e f X) (p : Fin 3)
    (hside : sarea (b,0) (1,e) (interiorPt X p) < 0) : (1457/250)*s ≤ e*(1-b) := by
  obtain ⟨rg,hrg⟩ := S.region_placement p
  have hr : Region.right.Contains V (interiorPt X p) := by
    have ht := S.region_BE p hrg
    cases rg
    · exact (lt_asymm hside ht).elim
    · exact hrg
    · exact (lt_asymm hside ht).elim
  have ht := mem_convexHull_of_inTriangle hr
  obtain ⟨hC,hS⟩ := S.right_container
  have hsub : ({(b,0),(c,0),(1,e)} : Set Point) ⊆ convexHull ℝ (rightContainer b e) := by
    rintro T hT
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp [rightContainer])
    · exact hC
    · exact subset_convexHull ℝ _ (by simp [rightContainer])
  have hT := convexHull_min hsub (convex_convexHull ℝ _) ht
  have hm : 93/2000 ≤ minTriangleArea ![(1,e),(b,0),(c,0),X 3,interiorPt X p] := by
    have hselect := S.domain.selection [3,1,2,9,p.val+6] (by simp)
      (by fin_cases p <;> decide) (by fin_cases p <;> decide)
    have he : atLabels W [3,1,2,9,p.val+6] = ![(1,e),(b,0),(c,0),X 3,interiorPt X p] := by
      funext i
      fin_cases i <;> fin_cases p <;> rfl
    rwa [he] at hselect
  obtain ⟨ha,_,_,_,hbc,hc,hae,_,_,_⟩ := S.anchors
  have hdet : sarea (1,e) (b,0) (1,0) = e*(1-b) := by unfold sarea; ring
  have hd : 0 < sarea (1,e) (b,0) (1,0) := by
    rw [hdet]
    exact mul_pos (ha.trans_le hae) (sub_pos.mpr (hbc.trans hc))
  have hcap := Nine.TypeII.endpointTriangleTheorem (1,e) (b,0) (1,0) _ _ _ hC hS hT
  rw [triangleArea_eq,abs_of_pos hd,hdet] at hcap
  have hs' : s ≤ Nine.TypeII.kEnd*(e*(1-b)) := by nlinarith only [hm,hcap]
  have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hscale : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsq]
  have hz := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hscale,one_mul] at hz
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hz,hroot]

private theorem Setting.interior_abs (S : Setting a h b c e f X) (p : Fin 3) (i j : Fin 6)
    (hne : i ≠ j) : s ≤ |sarea (cloud a h b c e f X (i.castLE (by decide)))
      (cloud a h b c e f X (j.castLE (by decide))) (interiorPt X p)| := by
  let k : Fin 10 := ⟨p.val+6,by omega⟩
  have hk : cloud a h b c e f X k = interiorPt X p := by fin_cases p <;> rfl
  rw [← hk]
  exact S.area_abs _ _ k (fun he => hne (Fin.ext (congrArg (fun i : Fin 10 => i.val) he)))
    (fun he => by have hh := congrArg Fin.val he; change j.val = p.val+6 at hh; omega)
    (fun he => by have hh := congrArg Fin.val he; change i.val = p.val+6 at hh; omega)

theorem Setting.right_wing_span (S : Setting a h b c e f X) (p : Fin 3)
    (hside : sarea (b,0) (1,e) (interiorPt X p) < 0) : 186/721 ≤ c-b := by
  let T := interiorPt X p
  have hBE : s ≤ -sarea (b,0) (1,e) T := by
    have ht := S.interior_abs p 1 3 (by decide)
    change s ≤ |sarea (b,0) (1,e) T| at ht
    rwa [abs_of_neg hside] at ht
  have hc₀ : 0 < sarea (c,0) (1,e) T := by
    fin_cases p
    · exact S.lower_above_CE
    · exact S.upperQ.2.1
    · exact S.upperR.2.1
  have hCE : s ≤ sarea (c,0) (1,e) T := by
    have ht := S.interior_abs p 2 3 (by decide)
    change s ≤ |sarea (c,0) (1,e) T| at ht
    rwa [abs_of_pos hc₀] at ht
  have hb₀ : 0 < sarea (b,0) (c,0) T := S.interior_in_hull p 1
  have hBC : s ≤ sarea (b,0) (c,0) T := by
    have ht := S.interior_abs p 1 2 (by decide)
    change s ≤ |sarea (b,0) (c,0) T| at ht
    rwa [abs_of_pos hb₀] at ht
  have hd := S.anchors.2.2.2.2.1
  have hg := mul_le_mul_of_nonneg_left S.ear_bounds.e_upper (sub_pos.mpr hd).le
  unfold sarea at hBE hCE hBC
  nlinarith only [hBE,hCE,hBC,hg]

theorem Setting.left_wing_span (S : Setting a h b c e f X) (p : Fin 3)
    (hside : 0 < sarea (0,a) (f,1) (interiorPt X p)) : 186/721 ≤ h-a := by
  let T := interiorPt X p
  have hAF : s ≤ sarea (0,a) (f,1) T := by
    have ht := S.interior_abs p 0 4 (by decide)
    change s ≤ |sarea (0,a) (f,1) T| at ht
    rwa [abs_of_pos hside] at ht
  have hf₀ : 0 < sarea (f,1) (0,h) T := S.interior_in_hull p 5
  have hFH : s ≤ sarea (f,1) (0,h) T := by
    have ht := S.interior_abs p 4 5 (by decide)
    change s ≤ |sarea (f,1) (0,h) T| at ht
    rwa [abs_of_pos hf₀] at ht
  have ha₀ : 0 < sarea (0,h) (0,a) T := S.interior_in_hull p 6
  have hHA : s ≤ sarea (0,h) (0,a) T := by
    have ht := S.interior_abs p 5 0 (by decide)
    change s ≤ |sarea (0,h) (0,a) T| at ht
    rwa [abs_of_pos ha₀] at ht
  have hg := mul_le_mul_of_nonneg_left S.ear_bounds.f_upper (sub_pos.mpr S.anchors.2.1).le
  unfold sarea at hAF hFH hHA
  nlinarith only [hAF,hFH,hHA,hg]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
