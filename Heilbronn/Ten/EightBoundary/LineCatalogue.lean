module

public import Heilbronn.Ten.EightBoundary.Setting
public import Heilbronn.Nine.EightBoundary.Basic
public import Heilbronn.Common.Plane
public import Heilbronn.Ten.EightBoundary.LineCaps
import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-!
# The line through the interior points

The line has no alternating signs on the cyclic boundary vertices. The
resulting catalogue records the two kinds of two-vertex cuts, the
three-vertex cut, and the two kinds of four-vertex cuts in
`n10/hand/N8_OP_LINE_CAPS.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue

/-- The eight-contact boundary octagon is the same as for nine points. -/
abbrev octagon := Heilbronn.Nine.EightBoundary.octagon

theorem eightConfig_castLE (a b c d e f g h : ℝ) (O Q : Point) (i : Fin 8) :
    eightConfig a b c d e f g h O Q (Fin.castLE (by decide) i) =
      octagon a b c d e f g h i := by
  fin_cases i <;> rfl

theorem octagon_convex {a b c d e f g h : ℝ} (hA : EightAnchors a b c d e f g h) :
    IsConvexPolygon (octagon a b c d e f g h) :=
  Heilbronn.Nine.EightBoundary.octagon_convex hA

/-- The Boolean signs of the line through `O,Q` on the eight cyclic vertices. -/
def lineWord (V : Fin 8 → Point) (O Q : Point) : Fin 8 → Bool :=
  fun i => if 0 < sarea O Q (V i) then true else false

@[simp] theorem lineWord_true {V : Fin 8 → Point} {O Q : Point} {i : Fin 8} :
    lineWord V O Q i = true ↔ 0 < sarea O Q (V i) := by
  simp [lineWord]

private theorem lineWord_not_true {V : Fin 8 → Point} {O Q : Point} {i : Fin 8} :
    lineWord V O Q i ≠ true ↔ sarea O Q (V i) ≤ 0 := by
  rw [ne_eq, lineWord_true, not_lt]

theorem lineWord_false {V : Fin 8 → Point} {O Q : Point} {i : Fin 8}
    (h : sarea O Q (V i) ≠ 0) : lineWord V O Q i = false ↔ sarea O Q (V i) < 0 := by
  simp [lineWord, le_iff_lt_or_eq, h]

/-- No four chronologically ordered labels have alternating signs. -/
def Nonalternating (w : Fin 8 → Bool) : Prop :=
  ∀ i j k l : Fin 8, i < j → j < k → k < l → w i = w k → w j = w l → w i = w j

private theorem not_alternating {A B C D O Q : Point}
    (a : 0 < sarea A B C) (b : 0 < sarea A B D)
    (c : 0 < sarea A C D) (d : 0 < sarea B C D)
    (p : 0 < sarea O Q A) (q : sarea O Q B ≤ 0)
    (r : 0 < sarea O Q C) (s : sarea O Q D ≤ 0) : False := by
  have h :
      sarea B C D * sarea O Q A - sarea A C D * sarea O Q B +
      sarea A B D * sarea O Q C - sarea A B C * sarea O Q D = 0 := by
    unfold sarea
    ring
  linarith only [h, mul_pos d p, mul_nonpos_of_nonneg_of_nonpos c.le q,
    mul_pos b r, mul_nonpos_of_nonneg_of_nonpos a.le s]

theorem lineWord_nonalternating {V : Fin 8 → Point} (hV : IsConvexPolygon V)
    (O Q : Point) : Nonalternating (lineWord V O Q) := by
  intro i j k l hij hjk hkl hik hjl
  by_cases hi : lineWord V O Q i = true <;> by_cases hj : lineWord V O Q j = true
  · exact hi.trans hj.symm
  · exfalso
    have hk : lineWord V O Q k = true := hik.symm.trans hi
    have hl : lineWord V O Q l ≠ true := fun hl => hj (hjl.trans hl)
    simp only [lineWord_true, lineWord_not_true, not_lt] at hi hj hk hl
    exact not_alternating (hV i j k hij hjk) (hV i j l hij (hjk.trans hkl))
      (hV i k l (hij.trans hjk) hkl) (hV j k l hjk hkl) hi hj hk hl
  · exfalso
    have hk : lineWord V O Q k ≠ true := fun hk => hi (hik.trans hk)
    have hl : lineWord V O Q l = true := hjl.symm.trans hj
    simp only [lineWord_true, lineWord_not_true, not_lt] at hi hj hk hl
    -- Reversing the line exchanges the two sides.
    have h :
        sarea (V j) (V k) (V l) * sarea O Q (V i) -
        sarea (V i) (V k) (V l) * sarea O Q (V j) +
        sarea (V i) (V j) (V l) * sarea O Q (V k) -
        sarea (V i) (V j) (V k) * sarea O Q (V l) = 0 := by
      unfold sarea
      ring
    linarith only [h,
      mul_nonpos_of_nonneg_of_nonpos (hV j k l hjk hkl).le hi,
      mul_pos (hV i k l (hij.trans hjk) hkl) hj,
      mul_nonpos_of_nonneg_of_nonpos (hV i j l hij (hjk.trans hkl)).le hk,
      mul_pos (hV i j k hij hjk) hl]
  · simpa using (Bool.eq_false_iff.mpr hi).trans (Bool.eq_false_iff.mpr hj).symm

/-- The representatives of the nonempty proper line-side arcs, up to square
symmetry and reversing the line. -/
inductive LineClass
  | one
  | sameSidePair
  | cornerPair
  | threeFive
  | sideFour
  | cornerFour
  deriving DecidableEq

instance : Fintype LineClass :=
  ⟨{.one, .sameSidePair, .cornerPair, .threeFive, .sideFour, .cornerFour},
    by intro c; cases c <;> decide⟩

def LineClass.word : LineClass → Fin 8 → Bool
  | .one => ![true, false, false, false, false, false, false, false]
  | .sameSidePair => ![true, false, false, false, false, false, false, true]
  | .cornerPair => ![false, false, false, false, false, false, true, true]
  | .threeFive => ![false, false, false, false, false, true, true, true]
  | .sideFour => ![false, false, false, false, true, true, true, true]
  | .cornerFour => ![true, false, false, false, false, true, true, true]

/-- On line words a square reflection reverses the determinant sign, as does
interchanging the two interior points. -/
def lineWordAct (refl rev : Bool) (r : Fin 4) (w : Fin 8 → Bool) (i : Fin 8) : Bool :=
  xor (xor refl rev) (w (labelPerm refl r i))

private def codedWord (w : Fin 256) (i : Fin 8) : Bool := w.val.testBit i.val

private theorem codedWord_surj (w : Fin 8 → Bool) : ∃ c, codedWord c = w := by
  let bs := List.ofFn w
  let bits := BitVec.ofBoolListLE bs
  refine ⟨⟨bits.toNat, by simpa [bs] using bits.isLt⟩, funext fun i => ?_⟩
  change bits.getLsbD i.val = w i
  dsimp only [bits]
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [bs, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

set_option maxSynthPendingDepth 16 in
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The finite catalogue after excluding alternating signs and constant words. -/
theorem lineClass_of_nonalternating (w : Fin 8 → Bool) (hw : Nonalternating w)
    (hpos : ∃ i, w i = true) (hneg : ∃ i, w i = false) :
    ∃ (c : LineClass) (refl rev : Bool) (r : Fin 4), ∀ i, lineWordAct refl rev r w i = c.word i := by
  obtain ⟨k, rfl⟩ := codedWord_surj w
  revert k
  unfold Nonalternating
  decide +kernel

/-- With contacts on AB and EF crossed in the target orientation, strict overlap
forces motion toward EF in both coordinates. -/
theorem coords_increase_of_corner_op_signs {a b e f : ℝ} {O Q : Point}
    (ha : 0 < a) (hb : 0 < b) (hea : a < e) (hfb : b < f)
    (hA : 0 < sarea O Q (0, a)) (hB : sarea O Q (b, 0) < 0)
    (hE : sarea O Q (1, e) < 0) (hF : 0 < sarea O Q (f, 1)) :
    O.1 < Q.1 ∧ O.2 < Q.2 := by
  let u := Q.1 - O.1
  let v := Q.2 - O.2
  have hab : 0 < u * a + v * b := by
    dsimp [u, v]
    unfold sarea at hA hB
    dsimp at hA hB
    linarith only [hA, hB]
  have hae : 0 < v - u * (e - a) := by
    dsimp [u, v]
    unfold sarea at hA hE
    dsimp at hA hE
    linarith only [hA, hE]
  have hbf : 0 < u - v * (f - b) := by
    dsimp [u, v]
    unfold sarea at hB hF
    dsimp at hB hF
    linarith only [hB, hF]
  have h : 0 < u ∧ 0 < v := by
    by_cases hu : 0 < u
    · exact ⟨hu, by linarith only [hae, mul_pos hu (sub_pos.mpr hea)]⟩
    · have hv : 0 < v := by
        by_contra! hv
        linarith only [hab, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) ha.le,
          mul_nonpos_of_nonpos_of_nonneg hv hb.le]
      exact ⟨by linarith only [hbf, mul_pos hv (sub_pos.mpr hfb)], hv⟩
  exact ⟨sub_pos.mp h.1, sub_pos.mp h.2⟩


/-! ### Reorientation by a square symmetry -/

private def tenLabel (refl rev : Bool) (r : Fin 4) (i : Fin 10) : Fin 10 :=
  if hi : i.val < 8 then Fin.castLE (by decide) (labelPerm refl r ⟨i.val, hi⟩)
  else if rev then if i = 8 then 9 else 8 else i

private theorem tenLabel_bijective (refl rev : Bool) (r : Fin 4) :
    Function.Bijective (tenLabel refl rev r) := by
  revert refl rev r
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

/-- Relabel the cyclic contacts after a square symmetry. The last two labels can
also be interchanged independently. -/
theorem eightConfig_symmetry (refl rev : Bool) (r : Fin 4) {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) :
    ∃ (a' b' c' d' e' f' g' h' : ℝ) (σ : Equiv.Perm (Fin 10)),
      EightAnchors a' b' c' d' e' f' g' h' ∧
      (∀ i, octagon a' b' c' d' e' f' g' h' i =
        (symOf refl r).apply (octagon a b c d e f g h (labelPerm refl r i))) ∧
      eightConfig a' b' c' d' e' f' g' h'
        ((symOf refl r).apply (if rev then Q else O)) ((symOf refl r).apply (if rev then O else Q)) =
        (symOf refl r).apply ∘ eightConfig a b c d e f g h O Q ∘ σ := by
  obtain ⟨a', b', c', d', e', f', g', h', hord, hoct⟩ := relabel_spec refl r hA
  refine ⟨a', b', c', d', e', f', g', h',
    Equiv.ofBijective _ (tenLabel_bijective refl rev r), hord, hoct, ?_⟩
  funext i
  change _ = (symOf refl r).apply (eightConfig a b c d e f g h O Q (tenLabel refl rev r i))
  by_cases hi : i.val < 8
  · simp only [tenLabel, hi, ↓reduceDIte, eightConfig_castLE]
    let j : Fin 8 := ⟨i.val, hi⟩
    have he : i = Fin.castLE (by decide) j := Fin.ext rfl
    calc
      _ = octagon a' b' c' d' e' f' g' h' j := by rw [he, eightConfig_castLE]
      _ = _ := hoct j
  · have he : i = 8 ∨ i = 9 := by
      have hi' := i.isLt
      simp only [Fin.ext_iff]
      omega
    rcases he with rfl | rfl <;> cases rev <;> rfl

theorem eightConfig_swapInteriors (a b c d e f g h : ℝ) (O Q : Point) :
    eightConfig a b c d e f g h Q O =
      eightConfig a b c d e f g h O Q ∘ Equiv.swap 8 9 := by
  funext i
  fin_cases i <;> rfl

/-! ### Interior points are inside the boundary octagon -/

private theorem first_interior_ab_pos {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q)) :
    0 < sarea (0, a) (b, 0) O := by
  rcases hA with ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _, _, _⟩
  have hAD : (0 : ℝ) < 1 - a := by linarith
  have hBD : (0 : ℝ) < 1 - b := by linarith
  have hL : 93 / 1000 ≤ (h - a) * O.1 := by
    have he : sarea (0, h) (0, a) O = (h - a) * O.1 := by unfold sarea; ring
    have hp : 0 < sarea (0, h) (0, a) O := by rw [he]; exact mul_pos (sub_pos.mpr hah) hO.1
    have ha := sarea_ge_of_le_min_of_pos (by norm_num : 0 < (93 / 2000 : ℝ)) hm 7 0 8 hp
    change 2 * (93 / 2000) ≤ sarea (0, h) (0, a) O at ha
    rw [he] at ha
    linarith
  have hJ : 93 / 1000 ≤ (c - b) * O.2 := by
    have he : sarea (b, 0) (c, 0) O = (c - b) * O.2 := by unfold sarea; ring
    have hp : 0 < sarea (b, 0) (c, 0) O := by
      rw [he]
      exact mul_pos (sub_pos.mpr hbc) hO.2.2.1
    have hb := sarea_ge_of_le_min_of_pos (by norm_num : 0 < (93 / 2000 : ℝ)) hm 1 2 8 hp
    change 2 * (93 / 2000) ≤ sarea (b, 0) (c, 0) O at hb
    rw [he] at hb
    linarith
  have hx : 93 / 1000 ≤ (1 - a) * O.1 :=
    hL.trans (mul_le_mul_of_nonneg_right (by linarith) hO.1.le)
  have hy : 93 / 1000 ≤ (1 - b) * O.2 :=
    hJ.trans (mul_le_mul_of_nonneg_right (by linarith) hO.2.2.1.le)
  by_contra! hbad
  have hn := two_le_abs (area_of_le_min hm 0 1 8)
  change 2 * (93 / 2000) ≤ |sarea (0, a) (b, 0) O| at hn
  rw [abs_of_nonpos hbad] at hn
  have hs : 93 / 1000 ≤ a * b - a * O.1 - b * O.2 := by
    unfold sarea at hn
    nlinarith only [hn]
  have hkey : (93 / 1000) * ((1 - a) + (1 - b) - (1 - a) * (1 - b)) ≤
      (1 - a) * (1 - b) * (a * b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le hBD.le),
      mul_le_mul_of_nonneg_left hy (mul_nonneg hb.le hAD.le),
      mul_le_mul_of_nonneg_left hs (mul_nonneg hAD.le hBD.le)]
  have hu : (93 / 1000 : ℝ) ≤ (5 * Real.sqrt 5 - 11) / 2 :=
    Heilbronn.Nine.TypeII.inCellV_bound_scalar hAD (by linarith) hBD (by linarith) (by
      simpa only [sub_sub_cancel] using hkey)
  have h5 : Real.sqrt 5 < 123 / 55 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith only [hu, h5]

/-- The first interior point is strictly inside the octagon. The corner edges
follow from the scalar empty-corner bound, transported by the four rotations. -/
theorem eightConfig_first_inPolygon {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q)) :
    InPolygon (octagon a b c d e f g h) O := by
  have hcorner (r : Fin 4) :
      0 < sarea (octagon a b c d e f g h (labelPerm false r 0))
        (octagon a b c d e f g h (labelPerm false r 1)) O := by
    obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hv, hcfg⟩ :=
      eightConfig_symmetry false false r (O := O) (Q := Q) hA
    have hm' : 93 / 2000 ≤ minTriangleArea
        (eightConfig a' b' c' d' e' f' g' h' ((symOf false r).apply O) ((symOf false r).apply Q)) := by
      simp only [Bool.false_eq_true, ite_false] at hcfg
      rw [hcfg, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
      exact hm
    have hp := first_interior_ab_pos hA' (hO.apply (symOf false r)) hm'
    change 0 < sarea (octagon a' b' c' d' e' f' g' h' 0)
      (octagon a' b' c' d' e' f' g' h' 1) ((symOf false r).apply O) at hp
    rw [hv 0, hv 1, symOf_sarea] at hp
    simpa using hp
  obtain ⟨_, hah, _, _, hbc, _, _, hde, _, _, hgf, _⟩ := hA
  intro i
  fin_cases i
  · simpa [labelPerm, finRotate_apply] using hcorner 0
  · simp [octagon, Heilbronn.Nine.EightBoundary.octagon, finRotate_apply, sarea]
    nlinarith only [mul_pos (sub_pos.mpr hbc) hO.2.2.1]
  · simpa [labelPerm, finRotate_apply] using hcorner 1
  · simp [octagon, Heilbronn.Nine.EightBoundary.octagon, finRotate_apply, sarea]
    nlinarith only [mul_pos (sub_pos.mpr hde) (sub_pos.mpr hO.2.1)]
  · simpa [labelPerm, finRotate_apply] using hcorner 2
  · simp [octagon, Heilbronn.Nine.EightBoundary.octagon, finRotate_apply, sarea]
    nlinarith only [mul_pos (sub_pos.mpr hgf) (sub_pos.mpr hO.2.2.2)]
  · simpa [labelPerm, finRotate_apply] using hcorner 3
  · simp [octagon, Heilbronn.Nine.EightBoundary.octagon, finRotate_apply, sarea]
    nlinarith only [mul_pos (sub_pos.mpr hah) hO.1]

theorem eightConfig_second_inPolygon {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q)) :
    InPolygon (octagon a b c d e f g h) Q := by
  apply eightConfig_first_inPolygon (Q := O) hA hQ
  rwa [eightConfig_swapInteriors, minTriangleArea_comp_perm]


/-! ### The cap containing the crossed segment -/

private def edgeParam (O Q A B : Point) : ℝ :=
  -sarea A B O / (sarea O Q A - sarea O Q B)

private theorem edgePoint_on_segment {O Q A B : Point}
    (hcross : sarea O Q A * sarea O Q B < 0) :
    O + edgeParam O Q A B • (Q - O) ∈ segment ℝ A B := by
  let d := sarea O Q A - sarea O Q B
  let k := sarea O Q A / d
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := by
    rcases mul_neg_iff.mp hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hd : 0 < d := sub_pos.mpr (hb.trans ha)
      exact ⟨div_nonneg ha.le hd.le, (div_le_one hd).2 (by dsimp [d]; linarith)⟩
    · have hd : d < 0 := sub_neg.mpr (ha.trans hb)
      exact ⟨(div_nonneg_iff).2 (Or.inr ⟨ha.le, hd.le⟩), (div_le_one_of_neg hd).2 (by
        dsimp [d]; linarith)⟩
  have hd : d ≠ 0 := by
    intro h
    have he : sarea O Q A = sarea O Q B := sub_eq_zero.mp h
    rw [he] at hcross
    exact (not_lt_of_ge (mul_self_nonneg _)) hcross
  have hX : O + edgeParam O Q A B • (Q - O) = AffineMap.lineMap A B k := by
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub, edgeParam] <;>
      change _ + (-sarea A B O / d) * _ = (sarea O Q A / d) * _ + _ <;>
      field_simp [hd] <;> dsimp [d] <;> unfold sarea <;> ring
  rw [hX]
  exact lineMap_mem_segment ℝ _ _ hk

private theorem linePoint_between (O Q : Point) {a b t : ℝ} (hab : a < b)
    (ha : a ≤ t) (hb : t ≤ b) :
    O + t • (Q - O) ∈ segment ℝ (O + a • (Q - O)) (O + b • (Q - O)) := by
  let k := (t - a) / (b - a)
  have hab' : 0 < b - a := sub_pos.mpr hab
  have hk : k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) hab'.le,
      (div_le_one hab').2 (sub_le_sub_right hb a)⟩
  have h : O + t • (Q - O) =
      AffineMap.lineMap (O + a • (Q - O)) (O + b • (Q - O)) k := by
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub, k] <;> field_simp <;> ring
  rw [h]
  exact lineMap_mem_segment ℝ _ _ hk

/-- The two sign-changing edges bracket the interior points at parameters
strictly below zero and above one on their common line. -/
theorem crossing_edge_parameters {O Q A B C D : Point}
    (hABO : 0 < sarea A B O) (hCDQ : 0 < sarea C D Q)
    (hAp : 0 < sarea O Q A) (hBn : sarea O Q B < 0)
    (hCn : sarea O Q C < 0) (hDp : 0 < sarea O Q D) :
    ∃ t₁ t₂ : ℝ, t₁ < 0 ∧ 1 < t₂ ∧
      O + t₁ • (Q-O) ∈ segment ℝ A B ∧ O + t₂ • (Q-O) ∈ segment ℝ C D := by
  let t₁ := edgeParam O Q A B
  let t₂ := edgeParam O Q C D
  have h₁ : t₁ < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hABO) (sub_pos.mpr (hBn.trans hAp))
  have h₂ : 1 < t₂ := by
    dsimp only [t₂, edgeParam]
    rw [lt_div_iff_of_neg (sub_neg.mpr (hCn.trans hDp)), one_mul]
    have hdelta : sarea O Q C - sarea O Q D = sarea C D Q - sarea C D O := by
      unfold sarea
      ring
    linarith only [hdelta, hCDQ]
  exact ⟨t₁,t₂,h₁,h₂,edgePoint_on_segment (mul_neg_of_pos_of_neg hAp hBn),
    edgePoint_on_segment (mul_neg_of_neg_of_pos hCn hDp)⟩

/-- Two sign-changing edges of a convex polygon bracket the interior points
on their common line. Thus both points lie in the convex hull of any set
containing the four edge endpoints. The two edges are directed in polygon order. -/
theorem cap_contains_of_crossing_edges {O Q A B C D : Point} {S : Set Point}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (hABO : 0 < sarea A B O) (hCDQ : 0 < sarea C D Q)
    (hAp : 0 < sarea O Q A) (hBn : sarea O Q B < 0)
    (hCn : sarea O Q C < 0) (hDp : 0 < sarea O Q D) :
    O ∈ convexHull ℝ S ∧ Q ∈ convexHull ℝ S := by
  obtain ⟨t₁,t₂,h₁,h₂,hAB,hCD⟩ :=
    crossing_edge_parameters hABO hCDQ hAp hBn hCn hDp
  have ht : t₁ < t₂ := by linarith only [h₁, h₂]
  have hCvx := convex_convexHull ℝ S
  have get (t : ℝ) (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂) : O + t • (Q - O) ∈ convexHull ℝ S := by
    apply hCvx.segment_subset ?_ ?_ (linePoint_between O Q ht ht₁ ht₂)
    · exact hCvx.segment_subset (subset_convexHull ℝ S hA) (subset_convexHull ℝ S hB) hAB
    · exact hCvx.segment_subset (subset_convexHull ℝ S hC) (subset_convexHull ℝ S hD) hCD
  constructor
  · simpa using get 0 h₁.le (by linarith only [h₂])
  · simpa [add_sub_cancel] using get 1 (by linarith only [h₁]) h₂.le


/-! ### Passing from the finite word catalogue to configurations -/

private theorem first_in_fan {V : Fin 8 → Point} {O : Point}
    (hV : IsConvexPolygon V) (hO : InPolygon V O) :
    ∃ i : Fin 8, O ∈ convexHull ℝ ({V 0, V i, V (i + 1)} : Set Point) := by
  by_contra! hno
  have step (i : Fin 8) (h1 : 0 < i) (h2 : i < 7)
      (hp : 0 < sarea (V 0) (V i) O) : 0 < sarea (V 0) (V (i + 1)) O := by
    by_contra! hnext
    have hi : i < i + 1 := by
      fin_cases i <;> norm_num [Fin.lt_def] at h2
      all_goals decide
    have hΔ := hV 0 i (i + 1) h1 hi
    have hc := hO i
    rw [finRotate_apply] at hc
    exact hno i (mem_convexHull_of_sarea hΔ hc.le
      (by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hnext) hp.le)
  have h1 : 0 < sarea (V 0) (V 1) O := hO 0
  have h2 := step 1 (by decide) (by decide) h1
  have h3 := step 2 (by decide) (by decide) h2
  have h4 := step 3 (by decide) (by decide) h3
  have h5 := step 4 (by decide) (by decide) h4
  have h6 := step 5 (by decide) (by decide) h5
  have h7 := step 6 (by decide) (by decide) h6
  have h70 : 0 < sarea (V 7) (V 0) O := hO 7
  rw [sarea_swap₁₂] at h70
  exact (not_lt_of_ge (le_of_lt h7)) (neg_pos.mp h70)

private theorem sarea_convexCombination (O Q A B C : Point) {a b c : ℝ}
    (h : a + b + c = 1) :
    sarea O Q ((a * A.1 + b * B.1 + c * C.1, a * A.2 + b * B.2 + c * C.2) : Point) =
      a * sarea O Q A + b * sarea O Q B + c * sarea O Q C := by
  unfold sarea
  linear_combination ((Q.1 - O.1) * O.2 - (Q.2 - O.2) * O.1) * h

/-- A nondegenerate line through an interior point takes both signs on the boundary. -/
theorem lineWord_both {V : Fin 8 → Point} {O Q : Point} (hV : IsConvexPolygon V)
    (hO : InPolygon V O) (hnz : ∀ i, sarea O Q (V i) ≠ 0) :
    (∃ i, lineWord V O Q i = true) ∧ (∃ i, lineWord V O Q i = false) := by
  obtain ⟨i, hi⟩ := first_in_fan hV hO
  obtain ⟨u, v, w, hu, hv, hw, hsum, heq⟩ := exists_bary_of_mem_convexHull hi
  have hz : u * sarea O Q (V 0) + v * sarea O Q (V i) +
      w * sarea O Q (V (i + 1)) = 0 := by
    rw [← sarea_convexCombination _ _ _ _ _ hsum, ← heq, sarea_self₁₃]
  have above (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
      0 < u * X + v * Y + w * Z := by
    have h0 := mul_nonneg hu hX.le
    have h1 := mul_nonneg hv hY.le
    have h2 := mul_nonneg hw hZ.le
    by_cases h : 0 < u
    · linarith only [mul_pos h hX, h1, h2]
    by_cases h' : 0 < v
    · linarith only [h0, mul_pos h' hY, h2]
    have : 0 < w := by linarith only [hsum, le_of_not_gt h, le_of_not_gt h']
    linarith only [h0, h1, mul_pos this hZ]
  constructor
  · by_contra! hn
    have neg (i : Fin 8) : 0 < -sarea O Q (V i) :=
      neg_pos.mpr ((lineWord_false (hnz i)).1 (Bool.eq_false_iff.mpr (hn i)))
    have := above _ _ _ (neg 0) (neg i) (neg (i + 1))
    linarith only [hz, this]
  · by_contra! hn
    have pos (i : Fin 8) : 0 < sarea O Q (V i) :=
      lineWord_true.1 (by cases hd : lineWord V O Q i; exact (hn i hd).elim; rfl)
    exact (above _ _ _ (pos 0) (pos i) (pos (i + 1))).ne' hz

theorem nonzero_line_at_contacts {a b c d e f g h : ℝ} {O Q : Point}
    (hpos : 0 < minTriangleArea (eightConfig a b c d e f g h O Q)) (i : Fin 8) :
    sarea O Q (octagon a b c d e f g h i) ≠ 0 := by
  have h8 : (8 : Fin 10) ≠ Fin.castLE (by decide) i := by
    intro he
    have h := congrArg Fin.val he
    have := i.isLt
    change (8 : ℕ) = i.val at h
    omega
  have h9 : (9 : Fin 10) ≠ Fin.castLE (by decide) i := by
    intro he
    have h := congrArg Fin.val he
    have := i.isLt
    change (9 : ℕ) = i.val at h
    omega
  have hs := sarea_ne_zero_of_min_pos hpos 8 9 (Fin.castLE (by decide) i) (by decide) h9 h8
  rwa [eightConfig_castLE] at hs

theorem lineWord_transform {V V' : Fin 8 → Point} {O Q : Point}
    (hnz : ∀ i, sarea O Q (V i) ≠ 0)
    (refl rev : Bool) (r : Fin 4)
    (hv : ∀ i, V' i = (symOf refl r).apply (V (labelPerm refl r i))) :
    lineWord V' ((symOf refl r).apply (if rev then Q else O))
      ((symOf refl r).apply (if rev then O else Q)) = lineWordAct refl rev r (lineWord V O Q) := by
  funext i
  have h := hnz (labelPerm refl r i)
  have hswap := sarea_swap₁₂ O Q (V (labelPerm refl r i))
  unfold lineWordAct lineWord
  rw [hv, symOf_sarea]
  rcases lt_or_gt_of_ne h with hn | hp
  · cases refl <;> cases rev <;> simp [hswap, hn, hn.le]
  · cases refl <;> cases rev <;> simp [hswap, hp, hp.le]

/-- Every competitive eight-contact configuration can be put into one of the
six nonconstant short-arc representatives by a square symmetry and relabeling. -/
theorem exists_lineClass {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q)) :
    ∃ (c₀ : LineClass) (a' b' c' d' e' f' g' h' : ℝ) (O' Q' : Point),
      EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare Q' ∧
      Congruent (eightConfig a' b' c' d' e' f' g' h' O' Q') (eightConfig a b c d e f g h O Q) ∧
      minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') =
        minTriangleArea (eightConfig a b c d e f g h O Q) ∧
      lineWord (octagon a' b' c' d' e' f' g' h') O' Q' = c₀.word := by
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm)
  obtain ⟨hp, hn⟩ := lineWord_both hV hOi hnz
  obtain ⟨c₀, refl, rev, r, hw⟩ :=
    lineClass_of_nonalternating _ (lineWord_nonalternating hV O Q) hp hn
  obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hoct, heq⟩ :=
    eightConfig_symmetry refl rev r (O := O) (Q := Q) hA
  let φ := symOf refl r
  let O' := φ.apply (if rev then Q else O)
  let Q' := φ.apply (if rev then O else Q)
  have hO' : InOpenSquare O' := by
    dsimp only [O']
    split
    · exact hQ.apply φ
    · exact hO.apply φ
  have hQ' : InOpenSquare Q' := by
    dsimp only [Q']
    split
    · exact hO.apply φ
    · exact hQ.apply φ
  have hcfg : eightConfig a' b' c' d' e' f' g' h' O' Q' =
      φ.apply ∘ eightConfig a b c d e f g h O Q ∘ σ := heq
  refine ⟨c₀, a', b', c', d', e', f', g', h', O', Q', hA', hO', hQ', ?_, ?_, ?_⟩
  · refine ⟨φ, σ.symm, fun i => ?_⟩
    simp [hcfg]
  · rw [hcfg, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  · exact (lineWord_transform hnz refl rev r hoct).trans (funext hw)


/-! ### The three short caps -/

private theorem read_true {c : LineClass} {V : Fin 8 → Point} {O Q : Point}
    (h : lineWord V O Q = c.word) {i : Fin 8} (hi : c.word i = true) :
    0 < sarea O Q (V i) :=
  lineWord_true.1 ((congrFun h i).trans hi)

private theorem read_false {c : LineClass} {V : Fin 8 → Point} {O Q : Point}
    (h : lineWord V O Q = c.word) (hnz : ∀ i, sarea O Q (V i) ≠ 0) {i : Fin 8}
    (hi : c.word i = false) : sarea O Q (V i) < 0 :=
  (lineWord_false (hnz i)).1 ((congrFun h i).trans hi)

/-- The one-vertex cut lies in the closed ear HAB. -/
theorem cap_contains_one {V : Fin 8 → Point} {O Q : Point}
    (hO : InPolygon V O) (hQ : InPolygon V Q)
    (h : lineWord V O Q = LineClass.one.word) (hnz : ∀ i, sarea O Q (V i) ≠ 0) :
    O ∈ convexHull ℝ ({V 7, V 0, V 1} : Set Point) ∧
      Q ∈ convexHull ℝ ({V 7, V 0, V 1} : Set Point) := by
  exact cap_contains_of_crossing_edges (A := V 0) (B := V 1) (C := V 7) (D := V 0)
    (by simp) (by simp) (by simp) (by simp) (hO 0) (hQ 7)
    (read_true h (i := 0) rfl) (read_false h hnz (i := 1) rfl)
    (read_false h hnz (i := 7) rfl) (read_true h (i := 0) rfl)

/-- The same-side pair cut lies in the closed quadrilateral ABGH. -/
theorem cap_contains_sameSidePair {V : Fin 8 → Point} {O Q : Point}
    (hO : InPolygon V O) (hQ : InPolygon V Q)
    (h : lineWord V O Q = LineClass.sameSidePair.word) (hnz : ∀ i, sarea O Q (V i) ≠ 0) :
    O ∈ convexHull ℝ ({V 0, V 1, V 6, V 7} : Set Point) ∧
      Q ∈ convexHull ℝ ({V 0, V 1, V 6, V 7} : Set Point) := by
  exact cap_contains_of_crossing_edges (A := V 0) (B := V 1) (C := V 6) (D := V 7)
    (by simp) (by simp) (by simp) (by simp) (hO 0) (hQ 6)
    (read_true h (i := 0) rfl) (read_false h hnz (i := 1) rfl)
    (read_false h hnz (i := 6) rfl) (read_true h (i := 7) rfl)

/-- The corner pair cut lies in the closed quadrilateral AFGH. -/
theorem cap_contains_cornerPair {V : Fin 8 → Point} {O Q : Point}
    (hO : InPolygon V O) (hQ : InPolygon V Q)
    (h : lineWord V O Q = LineClass.cornerPair.word) (hnz : ∀ i, sarea O Q (V i) ≠ 0) :
    O ∈ convexHull ℝ ({V 0, V 5, V 6, V 7} : Set Point) ∧
      Q ∈ convexHull ℝ ({V 0, V 5, V 6, V 7} : Set Point) := by
  exact cap_contains_of_crossing_edges (A := V 7) (B := V 0) (C := V 5) (D := V 6)
    (by simp) (by simp) (by simp) (by simp) (hO 7) (hQ 5)
    (read_true h (i := 7) rfl) (read_false h hnz (i := 0) rfl)
    (read_false h hnz (i := 5) rfl) (read_true h (i := 6) rfl)

theorem sarea_nonneg_of_hull {A B X : Point} {S : Set Point}
    (hX : X ∈ convexHull ℝ S) (hS : ∀ Y ∈ S, 0 ≤ sarea A B Y) :
    0 ≤ sarea A B X := by
  have hcvx : Convex ℝ {Y : Point | 0 ≤ sarea A B Y} := by
    intro Y hY Z hZ u v hu hv huv
    change 0 ≤ sarea A B Y at hY
    change 0 ≤ sarea A B Z at hZ
    change 0 ≤ sarea A B (u • Y + v • Z)
    have h : sarea A B (u • Y + v • Z) = u * sarea A B Y + v * sarea A B Z := by
      simp only [sarea, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((B.1 - A.1) * A.2 - (B.2 - A.2) * A.1) * huv
    rw [h]
    exact add_nonneg (mul_nonneg hu hY) (mul_nonneg hv hZ)
  have hsub : S ⊆ {Y : Point | 0 ≤ sarea A B Y} := fun Y hY => hS Y hY
  exact convexHull_min hsub hcvx hX

/-- Closed-polygon form of the same-side cap for the quadrilateral inequality. -/
theorem sameSidePair_closedPolygon {V : Fin 8 → Point} {X : Point}
    (hV : IsConvexPolygon V) (hX : X ∈ convexHull ℝ ({V 0, V 1, V 6, V 7} : Set Point)) :
    InClosedPolygon ![V 0, V 1, V 6, V 7] X := by
  have a := (hV 0 1 6 (by decide) (by decide)).le
  have b := (hV 0 1 7 (by decide) (by decide)).le
  have c := (hV 0 6 7 (by decide) (by decide)).le
  have d := (hV 1 6 7 (by decide) (by decide)).le
  intro i
  fin_cases i
  all_goals
    first
      | change 0 ≤ sarea (V 0) (V 1) X
      | change 0 ≤ sarea (V 1) (V 6) X
      | change 0 ≤ sarea (V 6) (V 7) X
      | change 0 ≤ sarea (V 7) (V 0) X
    apply sarea_nonneg_of_hull hX
    intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl | rfl
    all_goals first
      | exact a
      | exact b
      | exact d
      | exact le_of_eq (sarea_self₁₃ _ _).symm
      | exact le_of_eq (sarea_self₂₃ _ _).symm
      | (rwa [sarea_cycle])
      | (rwa [← sarea_cycle])

/-! ### The long arcs and the corner-edge orientation -/

/-- Every competitive configuration can be placed in one of the three
long-arc classes. -/
theorem exists_long_lineClass {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q)) :
    ∃ (c₀ : LineClass) (a' b' c' d' e' f' g' h' : ℝ) (O' Q' : Point),
      (c₀ = .threeFive ∨ c₀ = .sideFour ∨ c₀ = .cornerFour) ∧
      EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare Q' ∧
      Congruent (eightConfig a' b' c' d' e' f' g' h' O' Q') (eightConfig a b c d e f g h O Q) ∧
      minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') =
        minTriangleArea (eightConfig a b c d e f g h O Q) ∧
      lineWord (octagon a' b' c' d' e' f' g' h') O' Q' = c₀.word := by
  obtain ⟨c₀, a', b', c', d', e', f', g', h', O', Q', hA', hO', hQ', hcon, heq, hw⟩ :=
    exists_lineClass hA hO hQ hm
  have hm' : 93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') :=
    heq.symm ▸ hm
  have hiO := eightConfig_first_inPolygon hA' hO' hm'
  have hiQ := eightConfig_second_inPolygon hA' hQ' hm'
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm')
  have B := boundaryBounds_of_min hA' hm'
  refine ⟨c₀, a', b', c', d', e', f', g', h', O', Q', ?_, hA', hO', hQ', hcon, heq, hw⟩
  cases c₀
  case one =>
    exfalso
    obtain ⟨h1, h2⟩ := cap_contains_one hiO hiQ hw hnz
    exact not_two_in_closed_ear B hm' 0 h1 h2
  case sameSidePair =>
    exfalso
    obtain ⟨h1, h2⟩ := cap_contains_sameSidePair hiO hiQ hw hnz
    have h1' := sameSidePair_closedPolygon (octagon_convex hA') h1
    have h2' := sameSidePair_closedPolygon (octagon_convex hA') h2
    exact not_two_in_same_side_cap B hm' ⟨h1' 0, h1' 1, h1' 2, h1' 3⟩ ⟨h2' 0, h2' 1, h2' 2, h2' 3⟩
  case cornerPair =>
    exfalso
    obtain ⟨h1, h2⟩ := cap_contains_cornerPair hiO hiQ hw hnz
    have eSet : ({(0, a'), (f', 1), (g', 1), (0, h')} : Set Point) =
        {(f', 1), (g', 1), (0, h'), (0, a')} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact not_two_in_corner_cap B hm' (eSet ▸ h1) (eSet ▸ h2)
  case threeFive => exact Or.inl rfl
  case sideFour => exact Or.inr (Or.inl rfl)
  case cornerFour => exact Or.inr (Or.inr rfl)

/-- The corner-edge representative has the four required OP signs. -/
theorem cornerFour_op_signs {a b c d e f g h : ℝ} {O Q : Point}
    (hpos : 0 < minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    0 < sarea (0, a) O Q ∧ sarea (b, 0) O Q < 0 ∧
      sarea (1, e) O Q < 0 ∧ 0 < sarea (f, 1) O Q := by
  have hnz := nonzero_line_at_contacts hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sarea_cycle]
    exact read_true hw (i := 0) rfl
  · rw [← sarea_cycle]
    exact read_false hw hnz (i := 1) rfl
  · rw [← sarea_cycle]
    exact read_false hw hnz (i := 4) rfl
  · rw [← sarea_cycle]
    exact read_true hw (i := 5) rfl

/-- In the corner-edge representative the direction is increasing in both coordinates. -/
theorem cornerFour_coords_increase {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    O.1 < Q.1 ∧ O.2 < Q.2 := by
  have B := boundaryBounds_of_min hA hm
  obtain ⟨hea, _, hfb, _⟩ := B.overlap_rational
  have hnz := nonzero_line_at_contacts ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm)
  exact coords_increase_of_corner_op_signs hA.1 hA.2.2.2.1 (by linarith) (by linarith)
    (read_true hw (i := 0) rfl) (read_false hw hnz (i := 1) rfl)
    (read_false hw hnz (i := 4) rfl) (read_true hw (i := 5) rfl)

end Heilbronn.Ten.EightBoundary
