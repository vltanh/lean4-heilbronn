module

public import Heilbronn.Ten.SevenBoundary.Placements
public import Heilbronn.Ten.SixBoundary
public import Heilbronn.Ten.Hulls.EndpointCapacity

/-! The internal heptagon is partitioned by `HC` and `CE`. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.Heptagon

open Heilbronn.Nine.SevenBoundary (InHeptagon)
open Heilbronn.Nine.QuadrilateralHull (InQuad)

/-- Partition within the actual contact heptagon. -/
inductive Cell
  | lower | upper | ear
  deriving DecidableEq

instance : Fintype Cell := ⟨{.lower,.upper,.ear}, by intro x; cases x <;> decide⟩

/-- The two anchor quadrilaterals and the actual right ear. -/
def InCell (a h b c d e f : ℝ) (X : Point) : Cell → Prop
  | .lower => SixBoundary.InCell a h b c e f X .lower
  | .upper => SixBoundary.InCell a h b c e f X .upper
  | .ear => InTriangle X (c,0) (1,d) (1,e)

/-- All three free points, in the same order as in the seven-contact setting. -/
def freePoints (X Y Z : Point) : Fin 3 → Point := ![X,Y,Z]

open Classical in
def labels (a h b c d e f : ℝ) (X Y Z : Point) (cell : Cell) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => InCell a h b c d e f (freePoints X Y Z i) cell)

abbrev count (a h b c d e f : ℝ) (X Y Z : Point) (cell : Cell) := (labels a h b c d e f X Y Z cell).card

section
variable {a h b c d e f : ℝ} {X Y Z : Point}
local notation "P" => sevenConfig a h b c d e f X Y Z
local notation "U" => freePoints X Y Z
local notation "N" => count a h b c d e f X Y Z
local notation "s" => (93 / 1000 : ℝ)

theorem mem_labels {i : Fin 3} {k : Cell} : i ∈ labels a h b c d e f X Y Z k ↔ InCell a h b c d e f (U i) k := by
  classical
  simp [labels]

private theorem free_eq (i : Fin 3) : P (Fin.natAdd 7 i) = U i := by fin_cases i <;> rfl

private theorem free_ne (i : Fin 3) (j : Fin 10) (hj : j.val < 7) : j ≠ Fin.natAdd 7 i := by
  intro he
  have h := congrArg Fin.val he
  change j.val = 7 + i.val at h
  omega

private theorem ear_above (hA : SevenAnchors a h b c d e f) {T : Point}
    (hT : InTriangle T (c,0) (1,d) (1,e)) : 0 ≤ sarea (0,h) (c,0) T := by
  obtain ⟨⟨ha,hah,_,hb,hbc,hc,hd,hde,_,_,_⟩,_,_⟩ := hA
  refine QuadrilateralThree.chord_nonneg hT (by rw [sarea_self₂₃]) ?_ ?_
  · unfold sarea
    nlinarith only [mul_pos (hb.trans hbc) hd, mul_pos (ha.trans hah) (sub_pos.mpr hc)]
  · unfold sarea
    nlinarith only [mul_pos (hb.trans hbc) (hd.trans hde), mul_pos (ha.trans hah) (sub_pos.mpr hc)]

/-- Each inside point belongs to exactly one of the two quadrilaterals and the right ear. -/
theorem placement (hA : SevenAnchors a h b c d e f) (hm : 93 / 2000 ≤ minTriangleArea P)
    (i : Fin 3) (hi : InHeptagon a h b c d e f (U i)) : ∃! k, InCell a h b c d e f (U i) k := by
  let T := U i
  have hpos := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have nh := sarea_ne_zero_of_min_pos hpos 1 3 (Fin.natAdd 7 i) (by decide)
    (free_ne i 3 (by decide)) (free_ne i 1 (by decide))
  rw [free_eq] at nh
  have ne := sarea_ne_zero_of_min_pos hpos 3 5 (Fin.natAdd 7 i) (by decide)
    (free_ne i 5 (by decide)) (free_ne i 3 (by decide))
  rw [free_eq] at ne
  change sarea (0,h) (c,0) T ≠ 0 at nh
  change sarea (c,0) (1,e) T ≠ 0 at ne
  have hl (hL : InCell a h b c d e f T .lower) : sarea (0,h) (c,0) T < 0 := by
    rw [← neg_pos, ← sarea_swap₁₂ (0,h) (c,0)]
    exact hL.2.2.2
  have he (hE : InCell a h b c d e f T .ear) : sarea (c,0) (1,e) T < 0 := by
    rw [← neg_pos, ← sarea_swap₁₂ (c,0) (1,e)]
    exact hE.2.2
  rcases lt_or_gt_of_ne nh with nh | nh
  · have hL : InCell a h b c d e f T .lower :=
      ⟨hi.2.2.2.2.2.2, hi.1, hi.2.1, by rwa [sarea_swap₁₂, neg_pos]⟩
    refine ⟨.lower,hL,?_⟩
    intro k hk
    cases k
    · rfl
    · exfalso; exact (not_lt_of_ge (show 0 < sarea (0,h) (c,0) T from hk.1).le) nh
    · exfalso; exact (not_lt_of_ge (ear_above hA hk)) nh
  rcases lt_or_gt_of_ne ne with ne | ne
  · have hE : InCell a h b c d e f T .ear :=
      ⟨hi.2.2.1, hi.2.2.2.1, by rwa [sarea_swap₁₂, neg_pos]⟩
    refine ⟨.ear,hE,?_⟩
    intro k hk
    cases k
    · exfalso; exact (not_lt_of_ge nh.le) (hl hk)
    · exfalso; exact (not_lt_of_ge (show 0 < sarea (c,0) (1,e) T from hk.2.1).le) ne
    · rfl
  · have hU : InCell a h b c d e f T .upper := ⟨nh,ne,hi.2.2.2.2.1,hi.2.2.2.2.2.1⟩
    refine ⟨.upper,hU,?_⟩
    intro k hk
    cases k
    · exfalso; exact (not_lt_of_ge nh.le) (hl hk)
    · rfl
    · exfalso; exact (not_lt_of_ge ne.le) (he hk)

/-- Two different interior cells give different free-point labels. -/
theorem distinct_labels (hA : SevenAnchors a h b c d e f) (hm : 93 / 2000 ≤ minTriangleArea P)
    {i j : Fin 3} {k l : Cell} (hkl : k ≠ l) (hI : InHeptagon a h b c d e f (U i))
    (hk : InCell a h b c d e f (U i) k) (hl : InCell a h b c d e f (U j) l) : i ≠ j := by
  rintro rfl
  obtain ⟨u,_,hu⟩ := placement hA hm i hI
  exact hkl ((hu k hk).trans (hu l hl).symm)

/-- Relabeling the three free points preserves a lower bound on clearance. -/
theorem relabel_clearance {t : ℝ} (hm : t ≤ minTriangleArea P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t ≤ minTriangleArea (sevenConfig a h b c d e f (U i) (U j) (U k)) := by
  let q : Fin 3 → Fin 3 := ![i,j,k]
  have hq : Function.Injective q := by
    rw [← List.nodup_ofFn]
    simp [q,List.ofFn_succ,hij,hik,hjk]
  let p : Fin 10 → Fin 10 := Fin.append (Fin.castAdd 3) (Fin.natAdd 7 ∘ q)
  have hp : Function.Injective p :=
    Fin.append_injective_iff.mpr ⟨Fin.castAdd_injective 7 3, (Fin.natAdd_injective 3 7).comp hq,
      fun u v => free_ne (q v) (Fin.castAdd 3 u) u.isLt⟩
  apply min_sub hm _ p (by decide) hp
  intro i
  refine Fin.addCases (m := 7) (n := 3) (fun j => ?_) (fun j => ?_) i
  · simp only [p, Fin.append_left]
    fin_cases j <;> simp [sevenConfig]
  · simp only [p, Fin.append_right, Function.comp_apply, free_eq]
    fin_cases j <;> simp [q,freePoints]

/-- The three internal regions account for the three free points. -/
theorem sum_counts (hA : SevenAnchors a h b c d e f) (hm : 93 / 2000 ≤ minTriangleArea P)
    (hU : ∀ i, InHeptagon a h b c d e f (U i)) : N .lower + N .upper + N .ear = 3 := by
  classical
  choose u hu huniq using fun i => placement hA hm i (hU i)
  have hf (k : Cell) : Finset.univ.filter (fun i : Fin 3 => u i = k) = labels a h b c d e f X Y Z k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labels]
    exact ⟨fun h => h ▸ hu i, fun h => (huniq i k h).symm⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin 3))
    (Finset.univ : Finset Cell) u
  simp only [hf, Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hsum
  rw [show (Finset.univ : Finset Cell) = {.lower,.upper,.ear} from rfl] at hsum
  simpa [Finset.sum_insert, Cell.lower, Cell.upper, Cell.ear, add_assoc] using hsum

/-- Relabel the actual `D` as a seventh contact and use the six-anchor order on `A,H,B,C,E,F`. -/
def auxiliaryFree (d : ℝ) (X Y Z : Point) : Fin 4 → Point := ![X,Y,Z,(1,d)]

private def auxiliaryIndex : Fin 10 → Fin 10 := ![0,1,2,3,5,6,7,8,9,4]

private theorem auxiliaryIndex_injective : Function.Injective auxiliaryIndex := by decide

private theorem auxiliary_values (i : Fin 10) :
    SixBoundary.sixConfig a h b c e f (auxiliaryFree d X Y Z) i = P (auxiliaryIndex i) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SixBoundary.sixConfig, nConfig, sevenConfig, auxiliaryIndex, auxiliaryFree]

theorem auxiliary_clearance {t : ℝ} (hm : t ≤ minTriangleArea P) :
    t ≤ minTriangleArea (SixBoundary.sixConfig a h b c e f (auxiliaryFree d X Y Z)) :=
  min_sub hm _ auxiliaryIndex (by decide) auxiliaryIndex_injective auxiliary_values

theorem auxiliary_anchors (hA : SevenAnchors a h b c d e f) (heh : e ≤ h) :
    NAnchors a h b c e f := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,_,_,_,hbf,hfc⟩,hae,_⟩ := hA
  exact ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩

private theorem auxiliary_free_eq (i : Fin 3) : auxiliaryFree d X Y Z (Fin.castLE (by decide) i) = U i := by
  fin_cases i <;> rfl

/-- The N6 endpoint and quadrilateral bounds apply to the two heptagon regions. -/
theorem quad_capacities (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hU : ∀ i, U i ∈ unitSquare) (hm : 93 / 2000 ≤ minTriangleArea P) : N .lower ≤ 2 ∧ N .upper ≤ 2 := by
  let W := auxiliaryFree d X Y Z
  have h6 := auxiliary_anchors hA heh
  have hm6 := auxiliary_clearance hm
  have hW (i : Fin 4) : W i ∈ unitSquare := by
    obtain ⟨⟨_,_,_,_,_,_,hd,hde,he,_,_⟩,_,_⟩ := hA
    fin_cases i
    · exact hU 0
    · exact hU 1
    · exact hU 2
    · exact ⟨zero_le_one, le_rfl, hd.le, (hde.trans he).le⟩
  constructor
  · by_contra! hbad
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hbad
    let q : Fin 3 → Fin 4 := Fin.castLE (by decide)
    have hinj : Function.Injective q := Fin.castLE_injective _
    have each (i : Fin 3) (hi : InCell a h b c d e f (U i) .lower) :
        SixBoundary.InCell a h b c e f (W (q i)) .lower := by
      change SixBoundary.InCell a h b c e f (auxiliaryFree d X Y Z (Fin.castLE (by decide) i)) .lower
      rw [auxiliary_free_eq]
      exact hi
    exact SixBoundary.not_three_lower_closed h6 hW hm6 (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)
      (each i (mem_labels.mp hi)) (each j (mem_labels.mp hj)) (each k (mem_labels.mp hk))
  · have hcap := SixBoundary.upper_capacity h6 hm6
    let q : Fin 3 ↪ Fin 4 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
    have hsub : (labels a h b c d e f X Y Z .upper).map q ⊆ SixBoundary.cellIndices a h b c e f W .upper := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      apply SixBoundary.mem_cellIndices.mpr
      change SixBoundary.InCell a h b c e f (auxiliaryFree d X Y Z (Fin.castLE (by decide) j)) .upper
      rw [auxiliary_free_eq]
      exact mem_labels.mp hj
    have hcount : N .upper ≤ SixBoundary.cellCount a h b c e f W .upper := by
      simpa only [Finset.card_map] using Finset.card_le_card hsub
    exact hcount.trans hcap

private theorem rightContainer (hA : SevenAnchors a h b c d e f) :
    let V := convexHull ℝ ({(1,e), (b,0), (1,0)} : Set Point)
    (c,0) ∈ V ∧ (1,d) ∈ V ∧
      ∀ T, InCell a h b c d e f T .ear → T ∈ V := by
  obtain ⟨⟨_,_,_,_,hbc,hc,hd,hde,_,_,_⟩,_,_⟩ := hA
  have he := hd.trans hde
  have hb := hbc.trans hc
  have hdet : 0 < sarea (1,e) (b,0) (1,0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr hb)]
  have hC : (c,0) ∈ convexHull ℝ ({(1,e), (b,0), (1,0)} : Set Point) := by
    apply mem_convexHull_of_sarea hdet
    · simp [sarea]
    · unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hc.le)]
    · unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hbc.le)]
  have hD : (1,d) ∈ convexHull ℝ ({(1,e), (b,0), (1,0)} : Set Point) := by
    apply mem_convexHull_of_sarea hdet
    · unfold sarea; nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hb.le)]
    · simp [sarea]
    · unfold sarea; nlinarith only [mul_nonneg (sub_nonneg.mpr hde.le) (sub_nonneg.mpr hb.le)]
  refine ⟨hC,hD,fun T hT => ?_⟩
  apply (convexHull_min ?_ (convex_convexHull ℝ _)) (mem_convexHull_of_inTriangle hT)
  simp only [Set.insert_subset_iff]
  exact ⟨hC,hD,Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ (by simp))⟩

private theorem rightContainer_area (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hm : 93 / 2000 ≤ minTriangleArea P) : sarea (1,e) (b,0) (1,0) ≤ (1-s)^2 := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := hA
  have hABH : 0 < sarea (0,a) (b,0) (0,h) := by
    unfold sarea
    nlinarith only [mul_pos hb (sub_pos.mpr hah)]
  have hEFH : 0 < sarea (1,e) (f,1) (0,h) := by
    unfold sarea
    nlinarith only [mul_nonneg (hb.le.trans hbf) (sub_nonneg.mpr heh), hh]
  have hb' := sarea_ge_of_le_min_of_pos (by norm_num) hm 0 2 1 hABH
  have he' := sarea_ge_of_le_min_of_pos (by norm_num) hm 5 6 1 hEFH
  change 2 * (93/2000) ≤ sarea (0,a) (b,0) (0,h) at hb'
  change 2 * (93/2000) ≤ sarea (1,e) (f,1) (0,h) at he'
  unfold sarea at hb' he'
  have hbl : s ≤ b := by nlinarith only [hb', mul_nonneg hb.le (show 0 ≤ 1-h+a by linarith)]
  have heu : e ≤ 1-s := by
    nlinarith only [he', mul_nonneg (show 0 ≤ 1-f by linarith only [hfc,hc]) (sub_nonneg.mpr heh)]
  rw [show sarea (1,e) (b,0) (1,0) = e*(1-b) by unfold sarea; ring, pow_two]
  exact mul_le_mul heu (by linarith only [hbl]) (sub_nonneg.mpr (hbc.trans hc).le) (by norm_num)

private theorem two_ear_subconfiguration (hm : 93 / 2000 ≤ minTriangleArea P)
    {i j : Fin 3} (hij : i ≠ j) :
    93 / 2000 ≤ minTriangleArea ![(1,e),(b,0),(c,0),(1,d),U i,U j] := by
  let first : Fin 4 → Fin 10 := ![5,2,3,4]
  let last : Fin 2 → Fin 3 := ![i,j]
  refine min_sub hm _ (Fin.append first (Fin.natAdd 7 ∘ last)) (by decide)
    (Fin.append_injective_iff.mpr ⟨?_, ?_, ?_⟩) ?_
  · decide
  · have hinj : Function.Injective last := by
      intro u v he
      fin_cases u <;> fin_cases v <;> first | rfl | exact (hij he).elim | exact (hij he.symm).elim
    exact (Fin.natAdd_injective 3 7).comp hinj
  · intro u v
    exact free_ne (last v) (first u) (by fin_cases u <;> decide)
  · change ∀ u : Fin (4 + 2), _
    rw [Fin.forall_fin_add]
    constructor
    · intro u
      rw [Fin.append_left]
      fin_cases u <;> rfl
    · intro v
      rw [Fin.append_right, Function.comp_apply, free_eq]
      fin_cases v <;> rfl

/-- The actual ear cannot contain two of the three remaining points. -/
theorem ear_capacity (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hm : 93 / 2000 ≤ minTriangleArea P) : N .ear ≤ 1 := by
  by_contra! hbad
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hbad
  obtain ⟨hC,hD,hT⟩ := rightContainer hA
  have hdet : 0 < sarea (1,e) (b,0) (1,0) := by
    obtain ⟨⟨_,_,_,_,hbc,hc,hd,hde,_,_,_⟩,_,_⟩ := hA
    unfold sarea
    nlinarith only [mul_pos (hd.trans hde) (sub_pos.mpr (hbc.trans hc))]
  exact endpoint_six_small hdet (rightContainer_area hA heh hm)
    hC hD (hT _ (mem_labels.mp hi)) (hT _ (mem_labels.mp hj)) (two_ear_subconfiguration hm hij)

private theorem ear_area_floor (hm : 93 / 2000 ≤ minTriangleArea P) {i : Fin 3}
    (hi : InCell a h b c d e f (U i) .ear) : 3*s ≤ (1-c)*(e-d) := by
  let j := Fin.natAdd 7 i
  have h1 := sarea_ge_of_le_min_of_pos (by norm_num) hm 3 4 j
    (show 0 < sarea (P 3) (P 4) (P j) by rw [free_eq]; exact hi.1)
    (by decide) (free_ne i 4 (by decide)) (free_ne i 3 (by decide))
  have h2 := sarea_ge_of_le_min_of_pos (by norm_num) hm 4 5 j
    (show 0 < sarea (P 4) (P 5) (P j) by rw [free_eq]; exact hi.2.1)
    (by decide) (free_ne i 5 (by decide)) (free_ne i 4 (by decide))
  have h3 := sarea_ge_of_le_min_of_pos (by norm_num) hm 5 3 j
    (show 0 < sarea (P 5) (P 3) (P j) by rw [free_eq]; exact hi.2.2)
    (by decide) (free_ne i 3 (by decide)) (free_ne i 5 (by decide))
  have hsum := sarea_add_sarea_add_sarea (P 3) (P 4) (P 5) (P j)
  change _ = sarea (c,0) (1,d) (1,e) at hsum
  rw [show sarea (c,0) (1,d) (1,e) = (1-c)*(e-d) by unfold sarea; ring] at hsum
  linarith only [h1,h2,h3,hsum]

/-- Two lower points use too much area for an additional point in the right ear. -/
theorem not_two_lower_ear (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hm : 93 / 2000 ≤ minTriangleArea P) (hl : 2 ≤ N .lower) (he : 0 < N .ear) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
  obtain ⟨k,hk⟩ := Finset.card_pos.mp he
  let q : Fin 3 → Fin 4 := Fin.castLE (by decide)
  have hLift (u : Fin 3) (hu : u ∈ labels a h b c d e f X Y Z .lower) :
      SixBoundary.InCell a h b c e f (auxiliaryFree d X Y Z (q u)) .lower := by
    rw [show auxiliaryFree d X Y Z (q u) = U u from auxiliary_free_eq u]
    exact mem_labels.mp hu
  have hL := SixBoundary.lower_pair_area (auxiliary_anchors hA heh) (auxiliary_clearance hm)
    ((Fin.castLE_injective (by decide : 3 ≤ 4)).ne hij) (hLift i hi) (hLift j hj)
  have hE := ear_area_floor hm (mem_labels.mp hk)
  obtain ⟨⟨_,_,hh,_,_,hc,hd,_,_,_,_⟩,_,_⟩ := hA
  have he' := mul_le_mul_of_nonneg_left (show e-d ≤ h by linarith only [heh,hd])
    (sub_nonneg.mpr hc.le)
  linarith only [hh,hL,hE,he']

/-- The all-interior placement reduces to the four remaining rows in the hand proof. -/
theorem counts (hA : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hS : ∀ i, U i ∈ unitSquare) (hm : 93 / 2000 ≤ minTriangleArea P)
    (hU : ∀ i, InHeptagon a h b c d e f (U i)) :
    (N .lower,N .upper,N .ear) ∈ ({(1,2,0),(2,1,0),(0,2,1),(1,1,1)} : Finset (ℕ × ℕ × ℕ)) := by
  obtain ⟨hL,hU'⟩ := quad_capacities hA heh hS hm
  have hE := ear_capacity hA heh hm
  have hsum := sum_counts hA hm hU
  have hpair : ¬ (2 ≤ N .lower ∧ 0 < N .ear) := fun h => not_two_lower_ear hA heh hm h.1 h.2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The occupancies in the two quadrilaterals and the actual right ear. -/
def occupancies (a h b c d e f : ℝ) (X Y Z : Point) : ℕ × ℕ × ℕ :=
  (count a h b c d e f X Y Z .lower,count a h b c d e f X Y Z .upper,count a h b c d e f X Y Z .ear)

end
end Heilbronn.Ten.SevenBoundary.Heptagon
