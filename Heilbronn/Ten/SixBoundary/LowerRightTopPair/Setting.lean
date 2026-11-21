module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints

/-! Normalized labels for one lower point, one right point, and the top pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open LowerUpperPairSide (cloud pointAt pointAt_fin)
open OneCorner.LowerCentralSidePair (Domain)

structure Setting (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop where
  anchors : NAnchors a h b c e f
  free_open : ∀ i, InOpenSquare (X i)
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  lower : InCell a h b c e f (X 0) .lower
  right : InCell a h b c e f (X 1) .right
  topR : InCell a h b c e f (X 2) .top
  topS : InCell a h b c e f (X 3) .top
  top_order : 0 < sarea (1,e) (X 2) (X 3)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

private theorem cell_disjoint (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)) {i j : Fin 4} {u v : Cell}
    (huv : u ≠ v) (hi : InCell a h b c e f (X i) u) (hj : InCell a h b c e f (X j) v) : i ≠ j := by
  rintro rfl
  obtain ⟨_,_,huniq⟩ := free_placement ha hm i (hs i)
  exact huv ((huniq u hi).trans (huniq v hj).symm)

theorem exists_setting (ha : NAnchors a h b c e f) (hs : ∀ i, InOpenSquare (X i))
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hl : 0 < cellCount a h b c e f X .lower) (hr : 0 < cellCount a h b c e f X .right)
    (ht : 2 ≤ cellCount a h b c e f X .top) : ∃ Y, Setting a h b c e f Y := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hl
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hr
  obtain ⟨r,hr,s,hs',hrs⟩ := Finset.one_lt_card.mp ht
  have hp := mem_cellIndices.mp hp
  have hq := mem_cellIndices.mp hq
  have hr := mem_cellIndices.mp hr
  have hs' := mem_cellIndices.mp hs'
  have hpq := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .right) hp hq
  have hpr := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .top) hp hr
  have hps := cell_disjoint ha hs hm (by decide : Cell.lower ≠ .top) hp hs'
  have hqr := cell_disjoint ha hs hm (by decide : Cell.right ≠ .top) hq hr
  have hqs := cell_disjoint ha hs hm (by decide : Cell.right ≠ .top) hq hs'
  let ix : Fin 4 → Fin 4 := ![p,q,r,s]
  have hi : Function.Injective ix := by
    rw [← List.nodup_ofFn]
    simp [ix,List.ofFn_succ,hpq,hpr,hps,hqr,hqs,hrs]
  have hc := relabel_clearance hm ix hi
  have hpos := (by norm_num : (0:ℝ) < 93/2000).trans_le hc
  have hn := sarea_ne_zero_of_min_pos hpos 4 8 9 (by decide) (by decide) (by decide)
  change sarea (1,e) (X r) (X s) ≠ 0 at hn
  rcases hn.lt_or_gt with hh | hh
  · let iy := ix ∘ Equiv.swap 2 3
    have hc' := relabel_clearance hm iy (hi.comp (Equiv.swap 2 3).injective)
    have hR : 0 < sarea (1,e) (X s) (X r) := by rw [sarea_swap₂₃]; exact neg_pos.mpr hh
    exact ⟨X ∘ iy,⟨ha,fun i => hs (iy i),hc',hp,hq,hs',hr,hR⟩⟩
  · exact ⟨X ∘ ix,⟨ha,fun i => hs (ix i),hc,hp,hq,hr,hs',hh⟩⟩

theorem Setting.cloud_clearance (S : Setting a h b c e f X) :
    93/2000 ≤ minTriangleArea (cloud a h b c e f X) :=
  min_sub S.clearance _ (![0,2,3,4,5,1,6,7,8,9] : Fin 10 → Fin 10) (by decide) (by decide)
    (fun i => by fin_cases i <;> rfl)

theorem Setting.domain (S : Setting a h b c e f X) : Domain W := by
  have he : (fun i : Fin 10 => W i.val) = cloud a h b c e f X := funext pointAt_fin
  refine ⟨he ▸ S.cloud_clearance, ?_⟩
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  intro i
  rw [pointAt_fin]
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,(ha.trans_le hae).le,(heh.trans_lt hh).le⟩
  · exact ⟨(hb.trans_le hbf).le,(hfc.trans_lt hc).le,zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact (S.free_open 0).mem
  · exact (S.free_open 1).mem
  · exact (S.free_open 2).mem
  · exact (S.free_open 3).mem

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
