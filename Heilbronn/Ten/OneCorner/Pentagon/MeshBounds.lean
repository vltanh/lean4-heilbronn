module

public import Heilbronn.Ten.OneCorner.Pentagon.Setting

/-! Area bounds for the seven-face mesh in the exact pentagon proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (MeshLabelled mesh_ccw mesh_ineq mesh_connector_identities mesh_plucker_identities)

local notation "s" => (93 / 1000 : ℝ)

/-- The connector total, ear complements, and central area at the working clearance.
The last estimate uses the bound of one on the outer doubled area. -/
theorem mesh_bounds {A B C X Y Z : Point} (hp : 0 < sarea A B C) (hu : sarea A B C ≤ 1)
    (hmesh : MeshLabelled A B C X Y Z) (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![A,B,C,X,Y,Z]) :
    let T := sarea A Z Y + sarea B X Z + sarea C Y X
    (2427 / 500) * s ≤ T ∧
    (3927 / 500) * s ≤ sarea A B C - sarea A B Z ∧
    (3927 / 500) * s ≤ sarea A B C - sarea B C X ∧
    (3927 / 500) * s ≤ sarea A B C - sarea C A Y ∧
    (823 / 1000) < sarea A B C ∧
    sarea Z X Y < (8 / 5) * s := by
  let W : Fin 6 → Point := ![A,B,C,X,Y,Z]
  let a := sarea A Z Y
  let b := sarea B X Z
  let c := sarea C Y X
  let k := sarea Z X Y
  let e₁ := sarea A B Z
  let e₂ := sarea B C X
  let e₃ := sarea C A Y
  let T := a+b+c
  let u₁ := sarea A Z X
  let u₂ := sarea B X Y
  let u₃ := sarea C Y Z
  let v₁ := sarea A X Y
  let v₂ := sarea B Y Z
  let v₃ := sarea C Z X
  have signed (i j l : Fin 6) (hn₁ : i ≠ j) (hn₂ : j ≠ l) (hn₃ : i ≠ l)
      (hs : 0 < sarea (W i) (W j) (W l)) : s ≤ sarea (W i) (W j) (W l) := by
    have ha := two_le_abs (area_of_le_min hmin i j l hn₁ hn₂ hn₃)
    rw [abs_of_pos hs] at ha
    linarith only [ha]
  obtain ⟨g₁,g₂,g₃,ga,gb,gc,gk,gu₁,gu₂,gu₃,gv₁,gv₂,gv₃⟩ := mesh_ccw hp hmesh
  have h₁ : s ≤ e₁ := signed 0 1 5 (by decide) (by decide) (by decide) g₁
  have h₂ : s ≤ e₂ := signed 1 2 3 (by decide) (by decide) (by decide) g₂
  have h₃ : s ≤ e₃ := signed 2 0 4 (by decide) (by decide) (by decide) g₃
  have ha : s ≤ a := signed 0 5 4 (by decide) (by decide) (by decide) ga
  have hb : s ≤ b := signed 1 3 5 (by decide) (by decide) (by decide) gb
  have hc : s ≤ c := signed 2 4 3 (by decide) (by decide) (by decide) gc
  have hk : s ≤ k := signed 5 3 4 (by decide) (by decide) (by decide) gk
  have hu₁ : s ≤ u₁ := signed 0 5 3 (by decide) (by decide) (by decide) gu₁
  have hu₂ : s ≤ u₂ := signed 1 3 4 (by decide) (by decide) (by decide) gu₂
  have hu₃ : s ≤ u₃ := signed 2 4 5 (by decide) (by decide) (by decide) gu₃
  have hv₁ : s ≤ v₁ := signed 0 3 4 (by decide) (by decide) (by decide) gv₁
  have hv₂ : s ≤ v₂ := signed 1 4 5 (by decide) (by decide) (by decide) gv₂
  have hv₃ : s ≤ v₃ := signed 2 5 3 (by decide) (by decide) (by decide) gv₃
  have h18 : a = u₁+v₁-k ∧ b = u₂+v₂-k ∧ c = u₃+v₃-k :=
    mesh_connector_identities A B C X Y Z
  have h19 : e₁*k = a*b-u₁*v₂ ∧ e₂*k = b*c-u₂*v₃ ∧ e₃*k = c*a-u₃*v₁ :=
    mesh_plucker_identities A B C X Y Z
  have hSum : sarea A B C = e₁+e₂+e₃+T+k := by
    dsimp [e₁,e₂,e₃,T,a,b,c,k]
    unfold sarea
    ring
  have hconnect : 3 * ((1 + Real.sqrt 5) / 2) * s ≤ T :=
    mesh_ineq (by norm_num) h₁ h₂ h₃ ha hb hc hk hu₁ hu₂ hu₃ hv₁ hv₂ hv₃
      h18.1 h18.2.1 h18.2.2 h19.1 h19.2.1 h19.2.2
  have hroot : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hT : (2427 / 500) * s < T := by linarith only [hroot, hconnect]
  have hkmax : k < (8 / 5) * s := by
    by_contra! hlarge
    have hsumLo : 3*s ≤ T := by dsimp [T]; linarith only [ha,hb,hc]
    have hsumHi : T ≤ 1 - 3*s - (8/5)*s := by linarith only [h₁,h₂,h₃,hu,hSum,hlarge]
    have ha₁ := mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hv₂)
    have ha₂ := mul_nonneg (sub_nonneg.mpr hu₂) (sub_nonneg.mpr hv₃)
    have ha₃ := mul_nonneg (sub_nonneg.mpr hu₃) (sub_nonneg.mpr hv₁)
    have ke := mul_le_mul_of_nonneg_right (show 3*s ≤ e₁+e₂+e₃ by linarith only [h₁,h₂,h₃])
      (show 0 ≤ k by linarith only [hk])
    have ex : 6*s*k + s*T - 3*s^2 ≤ a*b+b*c+c*a := by
      dsimp only [T]
      nlinarith only [ha₁,ha₂,ha₃,ke,h18.1,h18.2.1,h18.2.2,h19.1,h19.2.1,h19.2.2]
    have ex' : a*b+b*c+c*a ≤ T^2/3 := by
      dsimp only [T]
      nlinarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
    let W₀ : ℝ := 1 - 3*s - (8/5)*s
    have mono : 0 ≤ (W₀-T)*(W₀+T-3*s) := mul_nonneg (sub_nonneg.mpr hsumHi)
      (by dsimp [W₀]; linarith only [hsumLo])
    norm_num [W₀] at mono
    nlinarith only [ex,ex',mono,hlarge]
  dsimp only
  exact ⟨hT.le, by linarith only [hT,hSum,h₂,h₃,hk], by linarith only [hT,hSum,h₁,h₃,hk],
    by linarith only [hT,hSum,h₁,h₂,hk], by linarith only [hT,hSum,h₁,h₂,h₃,hk], hkmax⟩

end Heilbronn.Ten.OneCorner.Pentagon
