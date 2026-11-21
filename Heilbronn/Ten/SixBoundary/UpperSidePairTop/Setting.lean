module

public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.CapBounds
public import Heilbronn.Ten.SixBoundary.Relabel

/-! One upper point, one top-cap point, and a nested pair in the right cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open TwoLowerCaps (Cap)

structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  upperP : InCell a h b c e f (X 0) .upper
  topQ : Cap.top.Outside h c e f (X 1)
  outerR : Cap.right.Outside h c e f (X 2)
  innerS : InTriangle (X 3) (1,e) (c,0) (X 2)
  innerS_support : InTriangle (X 3) (1,e) (b,0) (X 2)
  outer_area : 3*(93/1000) ≤ sarea (1,e) (c,0) (X 2)
  side_support : 347/500 ≤ e*(1-b)
  side_constraint : (93/1000)*(1+2*c-3*b) ≤ e*(c-b)*(1-c)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem Placement.rightS (p : Placement a h b c e f X) : Cap.right.Outside h c e f (X 3) := by
  change sarea (c,0) (1,e) (X 3) < 0
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr p.innerS.1

/-- Orient the side-pair labels using the nested actual cap triangle. -/
theorem exists_placement (hA : NAnchors a h b c e f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hp : InCell a h b c e f (X 0) .upper) (hq : Cap.top.Outside h c e f (X 1))
    (hr : Cap.right.Outside h c e f (X 2)) (hu : Cap.right.Outside h c e f (X 3)) :
    ∃ Y : Fin 4 → Point, Placement a h b c e f Y := by
  obtain ⟨i,j,he,hIn,hSupp,hArea,hSide,hConstraint⟩ :=
    right_pair_closed hA hm (by decide : (2 : Fin 4) ≠ 3) (hs 2) (hs 3) hr hu
  have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hcost : 347/500 ≤ e*(1-b) := by linarith only [hSide,hroot]
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨X,hA,hs,hm,hp,hq,hr,hIn,hSupp,hArea,hcost,hConstraint⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    exact ⟨X ∘ σ,hA,fun i => hs (σ i),relabel_clearance hm σ σ.injective,
      hp,hq,hu,hIn,hSupp,hArea,hcost,hConstraint⟩

theorem Placement.area_abs (p : Placement a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    93/1000 ≤ |sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k)| := by
  have ha := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  linarith only [ha]

theorem Placement.area_ne (p : Placement a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (sixConfig a h b c e f X i) (sixConfig a h b c e f X j)
      (sixConfig a h b c e f X k) ≠ 0 := by
  intro hn
  have ha := p.area_abs i j k hij hjk hik
  rw [hn,abs_zero] at ha
  norm_num at ha

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
