module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Setting
public import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! The actual octagon and its literal arc catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open Nine.RadialCatalogue (InPolygon)
open Nine.SevenBoundary (InHeptagon)
open SameUpperCap (capHull capNine)
open EightBoundary (lineWord Nonalternating)

def hullIndex : Fin 8 → Fin 10 := ![0,2,3,4,5,6,7,1]

theorem hullIndex_injective : Function.Injective hullIndex := by decide

theorem hullIndex_lt (i : Fin 8) : (hullIndex i).val < 8 := by revert i; decide

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G
local notation "Q" => sevenConfig a h b c d e f G O P

theorem hullIndex_spec (i : Fin 8) : V i = Q (hullIndex i) := by
  fin_cases i <;> simp [capHull,hullIndex,sevenConfig]

theorem Setting.hull_convex (S : Setting a h b c d e f G O P) : IsConvexPolygon V := by
  let j : Fin 9 → Fin 10 := Fin.snoc hullIndex 8
  have hj : Function.Injective j := by
    refine Fin.snoc_injective_iff.mpr ⟨hullIndex_injective,?_⟩
    rintro ⟨i,he⟩
    have hi := hullIndex_lt i
    rw [he] at hi
    exact (by decide : ¬ (8 : Fin 10).val < 8) hi
  have h9 : 93 / 2000 ≤ minTriangleArea (capNine a h b c d e f G O) := by
    apply min_sub (threshold_lt_Astar.le.trans S.clearance) _ j (by decide) hj
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [j,capNine,Fin.snoc_last]
      rfl
    · simpa only [j,Fin.snoc_castSucc,SameUpperCap.capNine_castSucc] using
        hullIndex_spec (G := G) (O := O) (P := P) (a := a) (h := h) (b := b) (c := c) (d := d) (e := e) (f := f) i
  exact SameUpperCap.hull_convex S.anchors S.exterior h9

private theorem left_of_heptagon_edges {W : Fin 7 → Point} {T : Point}
    (hT : InPolygon W T)
    (hnz : ∀ i : Fin 7, i ≠ 0 → sarea (W 0) (W i) T ≠ 0) :
    ∃ i : Fin 7, 0 < i ∧ i < 6 ∧ InTriangle T (W 0) (W i) (W (i+1)) := by
  by_contra! hno
  have step (i : Fin 7) (h1 : 0 < i) (h2 : i < 6)
      (hp : 0 < sarea (W 0) (W i) T) : 0 < sarea (W 0) (W (i+1)) T := by
    refine lt_of_le_of_ne ?_ (hnz (i+1) (by omega)).symm
    by_contra! hn
    have hside := hT i
    rw [finRotate_apply] at hside
    refine hno i h1 h2 ⟨hp,hside,?_⟩
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hn
  have h1 : 0 < sarea (W 0) (W 1) T := hT 0
  have h2 := step 1 (by decide) (by decide) h1
  have h3 := step 2 (by decide) (by decide) h2
  have h4 := step 3 (by decide) (by decide) h3
  have h5 := step 4 (by decide) (by decide) h4
  have h6 := step 5 (by decide) (by decide) h5
  have h60 : 0 < sarea (W 6) (W 0) T := hT 6
  rw [sarea_swap₁₂] at h60
  change 0 < sarea (W 0) (W 6) T at h6
  linarith only [h6,h60]

/-- A strictly interior heptagon point is strictly inside the enlarged octagon. -/
theorem Setting.in_octagon (S : Setting a h b c d e f G O P) (k : Fin 10)
    (hk : 8 ≤ k.val) (hT : InHeptagon a h b c d e f (Q k)) :
    InPolygon V (Q k) := by
  let T := Q k
  let r := Fin.succAbove (6 : Fin 8)
  let W : Fin 7 → Point := V ∘ r
  have rm : StrictMono r := Fin.strictMono_succAbove _
  have rv : ∀ i : Fin 7, r i = (![0,1,2,3,4,5,7] : Fin 7 → Fin 8) i := by decide +kernel
  have hV := S.hull_convex
  have hI : InPolygon W T := by
    intro i
    rw [finRotate_apply]
    have ev (j : Fin 7) : W j = V ((![0,1,2,3,4,5,7] : Fin 7 → Fin 8) j) :=
      congrArg V (rv j)
    rw [ev,ev]
    fin_cases i
    exacts [hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,hT.2.2.2.2.1,hT.2.2.2.2.2.1,hT.2.2.2.2.2.2]
  have hpos := Astar_pos.trans_le S.clearance
  have hne (i : Fin 8) : hullIndex i ≠ k := by
    intro he
    have e := congrArg Fin.val he
    have hv := hullIndex_lt i
    omega
  have hn (i : Fin 7) (hi : i ≠ 0) : sarea (W 0) (W i) T ≠ 0 := by
    change sarea (V (r 0)) (V (r i)) (Q k) ≠ 0
    rw [hullIndex_spec,hullIndex_spec]
    exact sarea_ne_zero_of_min_pos hpos _ _ _ (hullIndex_injective.ne (rm.injective.ne hi.symm))
      (hne _) (hne _)
  obtain ⟨i,h₀,h₆,hfan⟩ := left_of_heptagon_edges hI hn
  have hi : i < i+1 := by fin_cases i <;> first | decide | exact ((by decide : ¬ (6 : Fin 7) < 6) h₆).elim
  have h := @Nine.SixRadial.inPolygon_of_inTriangle 8 V hV _ _ _ (rm h₀) (rm hi) _ hfan
  intro i
  rw [finRotate_apply]
  exact h i

end

/-- The arc starting at a cyclic vertex, with length one through four. -/
def arcWord (start : Fin 8) (len : Fin 4) (i : Fin 8) : Bool :=
  decide ((i-start).val < len.val+1)

private def wordOfMask (mask : Fin 256) (i : Fin 8) : Bool := mask.val.testBit i.val

private theorem wordOfMask_surj (w : Fin 8 → Bool) : ∃ mask, wordOfMask mask = w := by
  let bs := List.ofFn w
  let bits := BitVec.ofBoolListLE bs
  refine ⟨⟨bits.toNat,by simpa [bs] using bits.isLt⟩,funext fun i => ?_⟩
  change bits.getLsbD i.val = w i
  dsimp only [bits]
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp only [bs,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.getD_some,Fin.eta]

set_option maxSynthPendingDepth 16 in
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- A nonconstant nonalternating word has a shorter arc of length one to four.
The four-vertex arcs are chosen with starting vertex among the first four. -/
theorem exists_arc (w : Fin 8 → Bool) (hw : Nonalternating w)
    (hp : ∃ i, w i = true) (hn : ∃ i, w i = false) :
    ∃ (start : Fin 8) (len : Fin 4) (reverse : Bool), (len = 3 → start.val < 4) ∧
      ∀ i, xor reverse (w i) = arcWord start len i := by
  obtain ⟨mask,rfl⟩ := wordOfMask_surj w
  revert mask
  unfold Nonalternating
  decide +kernel

/-- The line through the two heptagon points has one of the literal short arcs. -/
theorem Setting.line_arc {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) :
    ∃ (start : Fin 8) (len : Fin 4) (reverse : Bool), (len = 3 → start.val < 4) ∧
      ∀ i, xor reverse (lineWord (capHull a h b c d e f G) O P i) = arcWord start len i := by
  have hV := S.hull_convex
  have hin := S.in_octagon 8 (by decide) S.O_in
  have hn (i : Fin 8) : sarea O P (capHull a h b c d e f G i) ≠ 0 := by
    rw [hullIndex_spec (O := O) (P := P)]
    have hidx := hullIndex_lt i
    exact sarea_ne_zero_of_min_pos (Astar_pos.trans_le S.clearance) 8 9 _ (by decide)
      (fun h => by rw [← h] at hidx; exact (by decide : ¬ (9 : Fin 10).val < 8) hidx)
      (fun h => by rw [← h] at hidx; exact (by decide : ¬ (8 : Fin 10).val < 8) hidx)
  obtain ⟨hp,hm⟩ := EightBoundary.lineWord_both hV hin hn
  exact exists_arc _ (EightBoundary.lineWord_nonalternating hV O P) hp hm

end Heilbronn.Ten.SevenBoundary.SingleExterior
