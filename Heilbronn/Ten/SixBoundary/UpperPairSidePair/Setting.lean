module

public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds
public import Heilbronn.Ten.SixBoundary.Relabel

/-! The two upper points and the nested right-cap pair in the IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

structure Placement (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  upperP : InCell a h b c e f (X 0) .upper
  upperQ : InCell a h b c e f (X 1) .upper
  upper_order : sarea (0,h) (X 0) (X 1) < 0
  outerR : sarea (c,0) (1,e) (X 2) < 0
  innerS : InTriangle (X 3) (1,e) (c,0) (X 2)
  innerS_support : InTriangle (X 3) (1,e) (b,0) (X 2)
  outer_area : 3*(93/1000) ≤ sarea (1,e) (c,0) (X 2)
  side_support : 347/500 ≤ e*(1-b)
  side_constraint : (93/1000)*(1+2*c-3*b) ≤ e*(c-b)*(1-c)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X

theorem Placement.rightS (p : Placement a h b c e f X) : sarea (c,0) (1,e) (X 3) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr p.innerS.1

theorem Placement.area_abs (p : Placement a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    93/1000 ≤ |sarea (V i) (V j) (V k)| := by
  have ha := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  linarith only [ha]

theorem Placement.area_ne (p : Placement a h b c e f X) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 := by
  intro hn
  have ha := p.area_abs i j k hij hjk hik
  rw [hn,abs_zero] at ha
  norm_num at ha

/-- The ordering of the upper pair is independent of the nesting order in the cap. -/
theorem exists_placement (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V)
    (hp : InCell a h b c e f (X 0) .upper) (hq : InCell a h b c e f (X 1) .upper)
    (hr : sarea (c,0) (1,e) (X 2) < 0) (hs : sarea (c,0) (1,e) (X 3) < 0) :
    ∃ Y : Fin 4 → Point, Placement a h b c e f Y := by
  obtain ⟨i,j,he,hIn,hSupport,hArea,hSide,hConstraint⟩ :=
    right_pair_closed hA hm (by decide : (2 : Fin 4) ≠ 3) (hSq 2) (hSq 3) hr hs
  have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hcost : 347/500 ≤ e*(1-b) := by linarith only [hSide,hroot]
  have order_upper (Y : Fin 4 → Point) (hY : ∀ i, Y i ∈ unitSquare)
      (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f Y))
      (hP : InCell a h b c e f (Y 0) .upper) (hQ : InCell a h b c e f (Y 1) .upper)
      (hR : sarea (c,0) (1,e) (Y 2) < 0)
      (hInner : InTriangle (Y 3) (1,e) (c,0) (Y 2))
      (hSupp : InTriangle (Y 3) (1,e) (b,0) (Y 2))
      (hU : 3*(93/1000) ≤ sarea (1,e) (c,0) (Y 2)) :
      ∃ W : Fin 4 → Point, Placement a h b c e f W := by
    have h₀ := two_le_abs (area_of_le_min hmin 1 6 7 (by decide) (by decide) (by decide))
    change 2*(93/2000) ≤ |sarea (0,h) (Y 0) (Y 1)| at h₀
    have hn : sarea (0,h) (Y 0) (Y 1) ≠ 0 := by
      intro he
      rw [he,abs_zero] at h₀
      norm_num at h₀
    rcases lt_or_gt_of_ne hn with ht | ht
    · exact ⟨Y,hA,hY,hmin,hP,hQ,ht,hR,hInner,hSupp,hU,hcost,hConstraint⟩
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      have hswap : sarea (0,h) (Y 1) (Y 0) < 0 := by
        rw [sarea_swap₂₃]
        exact neg_lt_zero.mpr ht
      exact ⟨Y ∘ σ,hA,fun i => hY (σ i),relabel_clearance hmin σ σ.injective,
        hQ,hP,hswap,hR,hInner,hSupp,hU,hcost,hConstraint⟩
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact order_upper X hSq hm hp hq hr hIn hSupport hArea
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    exact order_upper (X ∘ σ) (fun i => hSq (σ i))
      (relabel_clearance hm σ σ.injective) hp hq hs hIn hSupport hArea

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
