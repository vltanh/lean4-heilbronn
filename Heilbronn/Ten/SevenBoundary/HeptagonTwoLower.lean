module

public import Heilbronn.Ten.SevenBoundary.Heptagon
public import Heilbronn.Ten.SixBoundary.TwoLowerSide

/-! The two-lower heptagon case uses the closed square side of the
six-contact side-cap theorem. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonTwoLower

open Normalization
open Nine.SevenBoundary (InHeptagon)

section
variable {a h b c d e f : ℝ} {X Y Z : Point}
local notation "V" => sevenConfig a h b c d e f X Y Z
local notation "U" => Heptagon.freePoints X Y Z

private theorem lower_side_clearance (hm : 93/2000 ≤ minTriangleArea V) :
    93/2000 ≤ minTriangleArea (SixBoundary.sixConfig a h b c e f (Heptagon.auxiliaryFree d X Y Z)) := by
  let σ : Equiv.Perm (Fin 10) :=
    Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9
  have eqv : SixBoundary.sixConfig a h b c e f (Heptagon.auxiliaryFree d X Y Z) = V ∘ σ := by
    funext i
    fin_cases i <;> rfl
  rwa [eqv,minTriangleArea_comp_perm]

private theorem excluded_ordered (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hX : X ∈ unitSquare) (hY : Y ∈ unitSquare) (hZ : Z ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea V)
    (hP : Heptagon.InCell a h b c d e f X .lower)
    (hQ : Heptagon.InCell a h b c d e f Y .lower)
    (hR : Heptagon.InCell a h b c d e f Z .upper) : False := by
  let W := Heptagon.auxiliaryFree d X Y Z
  have hm6 : 93/2000 ≤ minTriangleArea (SixBoundary.sixConfig a h b c e f W) :=
    lower_side_clearance hm
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,hae,_⟩ := hA
  have hA6 : NAnchors a h b c e f := ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩
  have hW (n : Fin 4) : W n ∈ unitSquare := by
    fin_cases n
    · exact hX
    · exact hY
    · exact hZ
    · exact ⟨zero_le_one,le_rfl,hd.le,(hde.trans he).le⟩
  have hD : SixBoundary.TwoLowerSide.Side.right.outside h c e f (W 3) := by
    change sarea (c,0) (1,e) (1,d) < 0
    unfold sarea
    nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr hde)]
  exact SixBoundary.TwoLowerSide.excluded (X := W) (u := .right) ⟨hA6,hW,hm6,hP,hQ,hR,hD⟩

/-- Two interior points of HABC and one of HCEF are impossible when
the height of E is no greater than the height of H. -/
theorem not_count (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hX : ∀ i, U i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea V)
    (hHull : ∀ i, InHeptagon a h b c d e f (U i))
    (hCount : Heptagon.occupancies a h b c d e f X Y Z = (2,1,0)) : False := by
  simp only [Heptagon.occupancies,Prod.mk.injEq] at hCount
  obtain ⟨hLower,hUpper,_⟩ := hCount
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (hLower.symm ▸ (by decide : 1 < 2))
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (hUpper.symm ▸ Nat.one_pos)
  have hi := Heptagon.mem_labels.mp hi
  have hj := Heptagon.mem_labels.mp hj
  have hk := Heptagon.mem_labels.mp hk
  have hik := Heptagon.distinct_labels hA hm (by decide) (hHull i) hi hk
  have hjk := Heptagon.distinct_labels hA hm (by decide) (hHull j) hj hk
  exact excluded_ordered hA heh (hX i) (hX j) (hX k)
    (Heptagon.relabel_clearance hm hij hik hjk) hi hj hk

end

end Heilbronn.Ten.SevenBoundary.HeptagonTwoLower
