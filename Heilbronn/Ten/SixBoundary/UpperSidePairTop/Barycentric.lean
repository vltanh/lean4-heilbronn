module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.OuterArea

/-! The side-pair barycentric bounds and the capacities of the three
subtriangles of the outer cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "t" => (93/1000 : ℝ)
local notation "E" => ((1,e) : Point)
local notation "C" => ((c,0) : Point)
local notation "R" => X 2
local notation "S" => X 3
local notation "U" => sarea E C R

theorem Placement.fan_clearance (p : Placement a h b c e f X) :
    t ≤ sarea C R S ∧ t ≤ sarea R E S ∧ t ≤ sarea E C S := by
  have h₁ := p.area_abs 3 8 9 (by decide) (by decide) (by decide)
  have h₂ := p.area_abs 8 4 9 (by decide) (by decide) (by decide)
  have h₃ := p.area_abs 4 3 9 (by decide) (by decide) (by decide)
  change t ≤ |sarea C R S| at h₁
  change t ≤ |sarea R E S| at h₂
  change t ≤ |sarea E C S| at h₃
  rw [abs_of_pos p.innerS.2.1] at h₁
  rw [abs_of_pos p.innerS.2.2] at h₂
  rw [abs_of_pos p.innerS.1] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem Placement.fan_ceiling (p : Placement a h b c e f X) :
    sarea C R S ≤ 31/200 ∧ sarea R E S ≤ 31/200 ∧ sarea E C S ≤ 31/200 := by
  have he := sarea_add_sarea_add_sarea E C R S
  obtain ⟨h₁,h₂,h₃⟩ := p.fan_clearance
  refine ⟨?_,?_,?_⟩ <;> linarith only [he,h₁,h₂,h₃,p.outer_ceiling]

/-- The affine representation retains at least 3/11 at every actual cap vertex. -/
theorem Placement.barycentric (p : Placement a h b c e f X) :
    ∃ x y z : ℝ, 3/11 ≤ x ∧ 3/11 ≤ y ∧ 3/11 ≤ z ∧ x+y+z = 1 ∧
      S = (x+y*c+z*R.1,x*e+z*R.2) ∧
      ∀ A B : Point, sarea A B S = x*sarea A B E+y*sarea A B C+z*sarea A B R := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle p.innerS)
  have he' : S = (x+y*c+z*R.1,x*e+z*R.2) := by simpa only [mul_one,mul_zero,add_zero] using he
  have hline (A B : Point) : sarea A B S = x*sarea A B E+y*sarea A B C+z*sarea A B R := by
    rw [he']
    unfold sarea
    dsimp only
    linear_combination (A.2*B.1-A.1*B.2)*hs
  have h₁ : sarea C R S = x*U := by
    rw [hline C R,sarea_self₁₃,sarea_self₂₃,sarea_cycle E C R]
    ring
  have h₂ : sarea R E S = y*U := by
    rw [hline R E,sarea_self₂₃,sarea_self₁₃,sarea_cycle C R E,sarea_cycle E C R]
    ring
  have h₃ : sarea E C S = z*U := by
    rw [hline E C,sarea_self₁₃,sarea_self₂₃]
    ring
  obtain ⟨hu,hv,hw⟩ := p.fan_clearance
  rw [h₁] at hu
  rw [h₂] at hv
  rw [h₃] at hw
  have pos {q : ℝ} (hq : 0 ≤ q) (hm : t ≤ q*U) : 3/11 ≤ q := by
    nlinarith only [hm,mul_nonneg hq (sub_nonneg.mpr p.outer_ceiling.le)]
  exact ⟨x,y,z,pos hx hu,pos hy hv,pos hz hw,hs,he',hline⟩

/-- Reserving 3/11 at each cap vertex gives the four stated affine bounds. -/
theorem Placement.inner_coordinates (p : Placement a h b c e f X) :
    5*c+3+3*R.1 ≤ 11*S.1 ∧ 11*S.1 ≤ 3*c+5+3*R.1 ∧
      3*e+3*R.2 ≤ 11*S.2 ∧ 11*S.2 ≤ 5*e+3*R.2 := by
  obtain ⟨x,y,z,hx,hy,hz,hSum,hS,_⟩ := p.barycentric
  obtain ⟨hr,hw,_,_,_,_,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  have h₁ := congrArg Prod.fst hS
  have h₂ := congrArg Prod.snd hS
  dsimp only at h₁ h₂
  have hc := p.anchors.2.2.2.2.2.1
  have he := p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1
  have hx' : 0 ≤ 11*x-3 := by linarith only [hx]
  have hy' : 0 ≤ 11*y-3 := by linarith only [hy]
  have hz' : 0 ≤ 11*z-3 := by linarith only [hz]
  refine ⟨?_,?_,?_,?_⟩
  · have hh := mul_nonneg hy' (sub_nonneg.mpr hc.le)
    have hr' := mul_nonneg hz' (sub_pos.mpr hr).le
    have haux := congrArg (fun u => c*u) hSum
    nlinarith only [h₁, haux, mul_nonneg hx' (sub_nonneg.mpr hc.le),hr']
  · have haux := congrArg (fun u : ℝ => 11*u) hSum
    nlinarith only [h₁,haux,mul_nonneg hy' (sub_nonneg.mpr hc.le),
      mul_nonneg hz' (sub_nonneg.mpr (p.square 2).2.1)]
  · nlinarith only [h₂,mul_nonneg hx' he.le,mul_nonneg hz' (p.square 2).2.2.1]
  · have haux := congrArg (fun u : ℝ => e*u) hSum
    nlinarith only [h₂,haux,mul_nonneg hy' he.le,mul_nonneg hz' (sub_nonneg.mpr hw.le)]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
