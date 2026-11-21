module

public import Heilbronn.Ten.SevenBoundary.Heptagon
public import Heilbronn.Ten.SixBoundary.Completion

/-! The two remaining heptagon counts reduce to the six-contact exclusions by
moving the lower right contact slightly inward. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonTwoUpper

open Nine.SevenBoundary (InHeptagon)
open scoped Topology

section
variable {a h b c d e f : ℝ} {X Y Z : Point}
local notation "V" => sevenConfig a h b c d e f X Y Z
local notation "U" => Heptagon.freePoints X Y Z

private theorem right_of_ear (hA : SevenAnchors a h b c d e f)
    (hZ : InOpenSquare Z) (hE : Heptagon.InCell a h b c d e f Z .ear) :
    SixBoundary.InCell a h b c e f Z .right := by
  obtain ⟨⟨_,_,_,_,_,hc,hd,hde,_,_,_⟩,_,_⟩ := hA
  have he : 0 < e := hd.trans hde
  change InTriangle Z (c,0) (1,d) (1,e) at hE
  change InTriangle Z (1,e) (c,0) (1,0)
  refine ⟨hE.2.2,?_,?_⟩
  · have hm := mul_pos (sub_pos.mpr hc) hZ.2.2.1
    unfold sarea
    linarith only [hm]
  · have hm := mul_pos he (sub_pos.mpr hZ.2.1)
    unfold sarea
    linarith only [hm]

private theorem perturb (hA : SevenAnchors a h b c d e f)
    (hm : Astar ≤ minTriangleArea V) :
    ∃ t : ℝ, InOpenSquare (1-t,d) ∧ SixBoundary.InCell a h b c e f (1-t,d) .right ∧
      93/2000 ≤ minTriangleArea (SixBoundary.sixConfig a h b c e f ![X,Y,Z,(1-t,d)]) := by
  let W (t : ℝ) : Fin 10 → Point := SixBoundary.sixConfig a h b c e f ![X,Y,Z,(1-t,d)]
  obtain ⟨⟨_,_,_,_,_,hc,hd,hde,he,_⟩,_,_⟩ := hA
  have he₀ : 0 < e := hd.trans hde
  have hD : 0 < (1-c)*(e-d)/e :=
    div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hde)) he₀
  have hcontinuous : Continuous fun t => minTriangleArea (W t) := by
    apply (continuous_minTriangleArea (by decide : 3 ≤ 10)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [W,SixBoundary.sixConfig,nConfig] <;> constructor <;> fun_prop
  have h0 : 93/2000 < minTriangleArea (W 0) := by
    have h := threshold_lt_Astar.trans_le (Heptagon.auxiliary_clearance hm)
    simpa [W,Heptagon.auxiliaryFree] using h
  have hnear : {t : ℝ | 93/2000 < minTriangleArea (W t)} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const hcontinuous).mem_nhds h0
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hnear
  let t : ℝ := min (min r 1) ((1-c)*(e-d)/e)/2
  have ht : 0 < t := div_pos (lt_min (lt_min hr (by norm_num)) hD) (by norm_num)
  have htR : t < r := by
    have hp := min_le_left (min r 1) ((1-c)*(e-d)/e)
    have hq := min_le_left r (1 : ℝ)
    dsimp [t] at ht ⊢
    linarith only [hp,hq,ht]
  have ht1 : t < 1 := by
    have hp := min_le_left (min r 1) ((1-c)*(e-d)/e)
    have hq := min_le_right r (1 : ℝ)
    dsimp [t] at ht ⊢
    linarith only [hp,hq,ht]
  have htD : t < (1-c)*(e-d)/e := by
    have hp := min_le_right (min r 1) ((1-c)*(e-d)/e)
    dsimp [t] at ht ⊢
    linarith only [hp,ht]
  have hr' : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htR
  have hgood := hb hr'
  refine ⟨t,⟨by linarith only [ht1],by linarith only [ht],hd,hde.trans he⟩,?_,hgood.le⟩
  change InTriangle (1-t,d) (1,e) (c,0) (1,0)
  refine ⟨?_,?_,?_⟩
  · have hprod := (lt_div_iff₀ he₀).mp htD
    unfold sarea
    linarith only [hprod]
  · have hprod := mul_pos (sub_pos.mpr hc) hd
    unfold sarea
    linarith only [hprod]
  · have hprod := mul_pos he₀ ht
    unfold sarea
    linarith only [hprod]

private theorem excluded_ordered (counts : SixBoundary.ExcludesCounts)
    (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hX : InOpenSquare X) (hY : InOpenSquare Y) (hZ : InOpenSquare Z)
    (hm : Astar ≤ minTriangleArea V)
    (hP : Heptagon.InCell a h b c d e f X .upper)
    (hQ : Heptagon.InCell a h b c d e f Y .upper)
    (hR : Heptagon.InCell a h b c d e f Z .lower ∨ Heptagon.InCell a h b c d e f Z .ear) : False := by
  obtain ⟨t,ht,hD,hm6⟩ := perturb hA hm
  let W : Fin 4 → Point := ![X,Y,Z,(1-t,d)]
  let N := SixBoundary.cellCount a h b c e f W
  have ha := Heptagon.auxiliary_anchors hA heh
  have hs (i : Fin 4) : InOpenSquare (W i) := by fin_cases i; exacts [hX,hY,hZ,ht]
  have hadd := SixBoundary.cellCount_sum ha hs hm6
  have h₀ : (0 : Fin 4) ∈ SixBoundary.cellIndices a h b c e f W .upper :=
    SixBoundary.mem_cellIndices.mpr hP
  have h₁ : (1 : Fin 4) ∈ SixBoundary.cellIndices a h b c e f W .upper :=
    SixBoundary.mem_cellIndices.mpr hQ
  have h₃ : (3 : Fin 4) ∈ SixBoundary.cellIndices a h b c e f W .right :=
    SixBoundary.mem_cellIndices.mpr hD
  have hU : 1 < N .upper := Finset.one_lt_card.mpr ⟨0,h₀,1,h₁,by decide⟩
  have hRight : 0 < N .right := Finset.card_pos.mpr ⟨3,h₃⟩
  change N .lower+N .upper+N .right+N .top+N .left = 4 at hadd
  have hcount : SixBoundary.occupancies a h b c e f W = (1,2,1,0,0) ∨
      SixBoundary.occupancies a h b c e f W = (0,2,2,0,0) := by
    rcases hR with hL | hE
    · have hLo : 0 < N .lower := Finset.card_pos.mpr
        ⟨2,SixBoundary.mem_cellIndices.mpr hL⟩
      have hc : SixBoundary.occupancies a h b c e f W = (1,2,1,0,0) := by
        change (N .lower,N .upper,N .right,N .top,N .left) = (1,2,1,0,0)
        simp only [Prod.mk.injEq]
        omega
      exact Or.inl hc
    · have hR₂ : 1 < N .right := Finset.one_lt_card.mpr
        ⟨2,SixBoundary.mem_cellIndices.mpr (right_of_ear hA hZ hE),3,h₃,by decide⟩
      have hc : SixBoundary.occupancies a h b c e f W = (0,2,2,0,0) := by
        change (N .lower,N .upper,N .right,N .top,N .left) = (0,2,2,0,0)
        simp only [Prod.mk.injEq]
        omega
      exact Or.inr hc
  exact (not_lt_of_ge hm6) (SixBoundary.minTriangleArea_lt_of_two_upper_right_cases counts ha hs hcount)

theorem not_counts (counts : SixBoundary.ExcludesCounts) (hA : SevenAnchors a h b c d e f)
    (heh : e ≤ h) (hX : ∀ i, InOpenSquare (U i)) (hm : Astar ≤ minTriangleArea V)
    (hHull : ∀ i, InHeptagon a h b c d e f (U i))
    (hCounts : Heptagon.occupancies a h b c d e f X Y Z ∈
      ({(1,2,0),(0,2,1)} : Finset (ℕ × ℕ × ℕ))) : False := by
  have hthreshold := threshold_lt_Astar.le.trans hm
  simp only [Finset.mem_insert,Finset.mem_singleton,Heptagon.occupancies,Prod.mk.injEq] at hCounts
  have hUpper : Heptagon.count a h b c d e f X Y Z .upper = 2 := by
    rcases hCounts with he | he <;> exact he.2.1
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (hUpper.symm ▸ (by decide : 1 < 2))
  have hi := Heptagon.mem_labels.mp hi
  have hj := Heptagon.mem_labels.mp hj
  have take (k : Fin 3) {cell : Heptagon.Cell} (hc : Heptagon.InCell a h b c d e f (U k) cell)
      (hneq : Heptagon.Cell.upper ≠ cell)
      (hr : Heptagon.InCell a h b c d e f (U k) .lower ∨
        Heptagon.InCell a h b c d e f (U k) .ear) : False := by
    have hik := Heptagon.distinct_labels hA hthreshold hneq (hHull i) hi hc
    have hjk := Heptagon.distinct_labels hA hthreshold hneq (hHull j) hj hc
    exact excluded_ordered counts hA heh (hX i) (hX j) (hX k)
      (Heptagon.relabel_clearance hm hij hik hjk) hi hj hr
  rcases hCounts with h | h
  · obtain ⟨k,hk⟩ := Finset.card_pos.mp (h.1.symm ▸ Nat.one_pos)
    exact take k (Heptagon.mem_labels.mp hk) (by decide) (Or.inl (Heptagon.mem_labels.mp hk))
  · obtain ⟨k,hk⟩ := Finset.card_pos.mp (h.2.2.symm ▸ Nat.one_pos)
    exact take k (Heptagon.mem_labels.mp hk) (by decide) (Or.inr (Heptagon.mem_labels.mp hk))

end
end Heilbronn.Ten.SevenBoundary.HeptagonTwoUpper
