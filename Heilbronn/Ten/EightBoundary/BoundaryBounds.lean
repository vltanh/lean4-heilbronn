module

public import Heilbronn.Ten.EightBoundary.Setting
public import Heilbronn.Nine.EightBoundary.Support
public import Heilbronn.Ten.Construction.Parameters

/-!
# The coordinate bounds for eight boundary contacts

The eight boundary ears give uniform bounds on the corner offsets, the four side
spans and the overlap of each pair of opposite contact intervals. Four triangles with
a side as base then bound each interior point. This follows `n10/hand/N8_BOUNDARY_RANGES.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

/-- The doubled area threshold used in the eight-contact exclusions. -/
abbrev boundaryThreshold : ℝ := 93 / 1000

/-- The eight clockwise distances from contacts to their nearest corners
along the square sides, starting at the lower-left corner. -/
def cornerOffsets (a b c d e f g h : ℝ) : List ℝ :=
  [a, b, 1 - c, d, 1 - e, 1 - f, g, 1 - h]

/-- The lengths of the left, bottom, right and top intervals between contacts. -/
def sideSpans (a b c d e f g h : ℝ) : List ℝ :=
  [h - a, c - b, e - d, f - g]

/-- The eight consecutive ear inequalities, with labels as in the nine-point proof. -/
structure EarBudgets (a b c d e f g h : ℝ) : Prop where
  t1 : boundaryThreshold ≤ b * (h - a)
  t2 : boundaryThreshold ≤ a * (c - b)
  t3 : boundaryThreshold ≤ d * (c - b)
  t4 : boundaryThreshold ≤ (1 - c) * (e - d)
  t5 : boundaryThreshold ≤ (1 - f) * (e - d)
  t6 : boundaryThreshold ≤ (1 - e) * (f - g)
  t7 : boundaryThreshold ≤ (1 - h) * (f - g)
  t8 : boundaryThreshold ≤ g * (h - a)

theorem earBudgets_of_min {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P)) :
    EarBudgets a b c d e f g h := by
  let firstEight : Fin 8 → Fin 10 := fun i => Fin.castLE (by decide) i
  have hinj : Function.Injective firstEight := Fin.castLE_injective _
  have hle := le_min_comp (m := 8) (by decide) (eightConfig a b c d e f g h O P) hinj
  have hcomp : eightConfig a b c d e f g h O P ∘ firstEight =
      Heilbronn.Nine.EightBoundary.octagon a b c d e f g h := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp] at hle
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
    Heilbronn.Nine.EightBoundary.budgets hA (by norm_num) (hmin.trans hle)
  have he : 2 * (93 / 2000 : ℝ) = boundaryThreshold := by norm_num
  rw [he] at t1 t2 t3 t4 t5 t6 t7 t8
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩

private theorem mean_product {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : boundaryThreshold ≤ u * x) (hy : boundaryThreshold ≤ v * y) :
    4 * boundaryThreshold ≤ (u + v) * (x + y) := by
  have hs : 0 < boundaryThreshold := by norm_num
  have hx' := pos_of_mul_pos_right (hs.trans_le hx) hu.le
  have hy' := pos_of_mul_pos_right (hs.trans_le hy) hv.le
  have hcross : boundaryThreshold * boundaryThreshold ≤ (u * y) * (v * x) := by
    calc
      boundaryThreshold * boundaryThreshold ≤ (u * x) * (v * y) :=
        mul_le_mul hx hy hs.le (mul_nonneg hu.le hx'.le)
      _ = (u * y) * (v * x) := by ring
  have hsq : (2 * boundaryThreshold) ^ 2 ≤ (u * y + v * x) ^ 2 := by
    nlinarith only [hcross, sq_nonneg (u * y - v * x)]
  have hsum := le_of_sq_le_sq hsq (by positivity)
  linarith only [hsum, hx, hy]

private theorem offset_upper {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : boundaryThreshold ≤ u * x) (hy : boundaryThreshold ≤ v * y)
    (hUV : u + v ≤ 1 - 31 / 251) : 4 * boundaryThreshold / (1 - 31 / 251) ≤ x + y := by
  have hs : 0 < boundaryThreshold := by norm_num
  have hx' := pos_of_mul_pos_right (hs.trans_le hx) hu.le
  have hy' := pos_of_mul_pos_right (hs.trans_le hy) hv.le
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 31 / 251)]
  calc
    4 * boundaryThreshold ≤ (u + v) * (x + y) := mean_product hu hv hx hy
    _ ≤ (1 - 31 / 251) * (x + y) := mul_le_mul_of_nonneg_right hUV (add_nonneg hx'.le hy'.le)
    _ = _ := mul_comm _ _

private theorem span_offset_ranges {a b c d e f g h : ℝ}
    (hA : EightAnchors a b c d e f g h) (T : EarBudgets a b c d e f g h) :
    (∀ t ∈ cornerOffsets a b c d e f g h, 31 / 251 < t ∧ t ≤ 31657 / 55000) ∧
    (∀ t ∈ sideSpans a b c d e f g h, 5115 / 31657 ≤ t ∧ t < 753 / 1000) := by
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := hA
  let l := h - a
  let j := c - b
  let r := e - d
  let t := f - g
  have hl : 0 < l := sub_pos.mpr hL
  have hj : 0 < j := sub_pos.mpr hJ
  have hr : 0 < r := sub_pos.mpr hR
  have ht : 0 < t := sub_pos.mpr hT
  let m := max (max l j) (max r t)
  have hLm : l ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hJm : j ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hRm : r ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hTm : t ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : 0 < m := hl.trans_le hLm
  have hprod {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ m) (huw : boundaryThreshold ≤ u * w) :
      boundaryThreshold ≤ u * m := huw.trans (mul_le_mul_of_nonneg_left hw hu)
  have am := hprod ha.le hJm T.t2
  have bm := hprod hb.le hLm T.t1
  have cm := hprod (sub_nonneg.mpr hc.le) hRm T.t4
  have dm := hprod hd.le hJm T.t3
  have em := hprod (sub_nonneg.mpr he.le) hTm T.t6
  have fm := hprod (sub_nonneg.mpr hf.le) hRm T.t5
  have gm := hprod hg.le hLm T.t8
  have hhm := hprod (sub_nonneg.mpr hh.le) hTm T.t7
  have hquad : 2 * boundaryThreshold ≤ m * (1 - m) := by
    have h₁ : 2 * boundaryThreshold ≤ m * (1 - l) := by dsimp [l]; linarith only [am, hhm]
    have h₂ : 2 * boundaryThreshold ≤ m * (1 - j) := by dsimp [j]; linarith only [bm, cm]
    have h₃ : 2 * boundaryThreshold ≤ m * (1 - r) := by dsimp [r]; linarith only [dm, em]
    have h₄ : 2 * boundaryThreshold ≤ m * (1 - t) := by dsimp [t]; linarith only [fm, gm]
    have hchoice : m = l ∨ m = j ∨ m = r ∨ m = t := by
      dsimp [m]
      rcases max_choice (max l j) (max r t) with h | h
      · rw [h]; exact (max_choice l j).imp_right Or.inl
      · rw [h]; exact Or.inr (Or.inr (max_choice r t))
    rcases hchoice with h | h | h | h
    · simpa only [h] using h₁
    · simpa only [h] using h₂
    · simpa only [h] using h₃
    · simpa only [h] using h₄
  have hm' : m < 753 / 1000 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ m + 753 / 1000 - 1 by linarith)
    dsimp [boundaryThreshold] at hquad
    nlinarith only [hquad, hp]
  have lower {u : ℝ} (hu : 0 < u) (ha' : boundaryThreshold ≤ u * m) : 31 / 251 < u := by
    have hp := mul_lt_mul_of_pos_left hm' hu
    dsimp [boundaryThreshold] at ha'
    linarith only [ha', hp]
  have alo := lower ha am
  have blo := lower hb bm
  have clo := lower (sub_pos.mpr hc) cm
  have dlo := lower hd dm
  have elo := lower (sub_pos.mpr he) em
  have flo := lower (sub_pos.mpr hf) fm
  have glo := lower hg gm
  have hlo := lower (sub_pos.mpr hh) hhm
  have normalizeCap : 4 * boundaryThreshold / (1 - 31 / 251) = 1 - 31657 / 55000 := by norm_num
  have ahi : a ≤ 31657 / 55000 := by
    have hx := offset_upper (x := h - a) (y := 1 - h) hg ht T.t8
      (by rw [mul_comm]; exact T.t7) (by dsimp [t]; linarith only [flo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have bhi : b ≤ 31657 / 55000 := by
    have hx := offset_upper (x := c - b) (y := 1 - c) hd hr T.t3
      (by rw [mul_comm]; exact T.t4) (by dsimp [r]; linarith only [elo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have chi : 1 - c ≤ 31657 / 55000 := by
    have hx := offset_upper (x := c - b) (y := b) ha hl T.t2
      (by rw [mul_comm]; exact T.t1) (by dsimp [l]; linarith only [hlo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have dhi : d ≤ 31657 / 55000 := by
    have hx := offset_upper (x := e - d) (y := 1 - e) (sub_pos.mpr hf) ht T.t5
      (by rw [mul_comm]; exact T.t6) (by dsimp [t]; linarith only [glo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have ehi : 1 - e ≤ 31657 / 55000 := by
    have hx := offset_upper (x := e - d) (y := d) (sub_pos.mpr hc) hj T.t4
      (by rw [mul_comm]; exact T.t3) (by dsimp [j]; linarith only [blo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have fhi : 1 - f ≤ 31657 / 55000 := by
    have hx := offset_upper (x := f - g) (y := g) (sub_pos.mpr hh) hl T.t7
      (by rw [mul_comm]; exact T.t8) (by dsimp [l]; linarith only [alo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have ghi : g ≤ 31657 / 55000 := by
    have hx := offset_upper (x := f - g) (y := 1 - f) (sub_pos.mpr he) hr T.t6
      (by rw [mul_comm]; exact T.t5) (by dsimp [r]; linarith only [dlo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have hhi : 1 - h ≤ 31657 / 55000 := by
    have hx := offset_upper (x := h - a) (y := a) hb hj T.t1
      (by rw [mul_comm]; exact T.t2) (by dsimp [j]; linarith only [clo])
    rw [normalizeCap] at hx
    linarith only [hx]
  have spanLower {u w : ℝ} (hw : 0 < w) (hu : u ≤ 31657 / 55000)
      (ht : boundaryThreshold ≤ u * w) : 5115 / 31657 ≤ w := by
    have hp := mul_le_mul_of_nonneg_right hu hw.le
    dsimp [boundaryThreshold] at ht
    linarith only [hp, ht]
  constructor
  · intro x hx
    simp only [cornerOffsets, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨alo, ahi⟩, ⟨blo, bhi⟩, ⟨clo, chi⟩, ⟨dlo, dhi⟩,
      ⟨elo, ehi⟩, ⟨flo, fhi⟩, ⟨glo, ghi⟩, ⟨hlo, hhi⟩]
  · intro x hx
    simp only [sideSpans, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨spanLower hl bhi T.t1, hLm.trans_lt hm'⟩,
      ⟨spanLower hj ahi T.t2, hJm.trans_lt hm'⟩, ⟨spanLower hr chi T.t4, hRm.trans_lt hm'⟩,
      ⟨spanLower ht ehi T.t6, hTm.trans_lt hm'⟩]

/-- The exact lower bound on each of the four opposite-side overlaps. -/
def overlapBound : ℝ := (6 + 4 * Real.sqrt 2) * boundaryThreshold - 1

theorem rational_lt_overlapBound : 21 / 250 < overlapBound := by
  have h : (707 / 500 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold overlapBound
  dsimp [boundaryThreshold]
  linarith only [h]

private theorem mean_offset_upper {α β p q X Y : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hp : 0 < p)
    (hXeq : X = 1 - α - q) (hYeq : Y = 1 - β - p)
    (ha : boundaryThreshold ≤ α * Y) (hq : boundaryThreshold ≤ q * Y)
    (hpX : boundaryThreshold ≤ p * X) : β ≤ 1 - (3 + 2 * Real.sqrt 2) * boundaryThreshold := by
  let s := boundaryThreshold
  have hXY : X * Y ≤ Y - 2 * s := by
    rw [hXeq]
    linarith only [ha, hq]
  let z := Y - 2 * s
  have hz : 0 < z := (mul_pos hX hY).trans_le hXY
  have hpz : s * z + 2 * s ^ 2 ≤ p * z := by
    have h₁ := mul_le_mul_of_nonneg_left hXY hp.le
    have h₂ := mul_le_mul_of_nonneg_right hpX hY.le
    dsimp [z, s] at *
    nlinarith only [h₁, h₂]
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, hroot]
  have hquad : (2 * Real.sqrt 2 * s) * z ≤ (z + (p - s)) * z := by
    nlinarith only [hpz, sq_nonneg (z - Real.sqrt 2 * s), he]
  have hlin := le_of_mul_le_mul_right hquad hz
  dsimp [z, s] at hlin
  linarith only [hlin, hYeq]

private theorem overlap_ranges {a b c d e f g h : ℝ}
    (hA : EightAnchors a b c d e f g h) (T : EarBudgets a b c d e f g h) :
    overlapBound ≤ e - a ∧ overlapBound ≤ h - d ∧
    overlapBound ≤ f - b ∧ overlapBound ≤ c - g := by
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := hA
  let α := (a + 1 - e) / 2
  let β := (b + 1 - f) / 2
  let p := (1 - c + g) / 2
  let q := (d + 1 - h) / 2
  let X := (h - a + (e - d)) / 2
  let Y := (c - b + (f - g)) / 2
  have hX : 0 < X := by dsimp [X]; linarith
  have hY : 0 < Y := by dsimp [Y]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hXe : X = 1 - α - q := by dsimp [X, α, q]; ring
  have hYe : Y = 1 - β - p := by dsimp [Y, β, p]; ring
  have haY : boundaryThreshold ≤ α * Y := by
    have hm := mean_product ha (sub_pos.mpr he) T.t2 T.t6
    dsimp [α, Y]
    convert div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
  have hqY : boundaryThreshold ≤ q * Y := by
    have hm := mean_product hd (sub_pos.mpr hh) T.t3 T.t7
    dsimp [q, Y]
    convert div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
  have hbX : boundaryThreshold ≤ β * X := by
    have hm := mean_product hb (sub_pos.mpr hf) T.t1 T.t5
    dsimp [β, X]
    convert div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
  have hpX : boundaryThreshold ≤ p * X := by
    have hm := mean_product (sub_pos.mpr hc) hg T.t4 T.t8
    dsimp [p, X]
    convert div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
  have hβ' := mean_offset_upper hX hY hp hXe hYe haY hqY hpX
  have hp' := mean_offset_upper hX hY hβ hXe (show Y = 1 - p - β by linarith only [hYe])
    haY hqY hbX
  have hα' := mean_offset_upper hY hX hq hYe hXe hbX hpX hqY
  have hq' := mean_offset_upper hY hX hα hYe (show X = 1 - q - α by linarith only [hXe])
    hbX hpX haY
  dsimp [α, β, p, q] at hα' hβ' hp' hq'
  unfold overlapBound
  dsimp [boundaryThreshold] at hα' hβ' hp' hq' ⊢
  exact ⟨by linarith only [hα'], by linarith only [hq'], by linarith only [hβ'],
    by linarith only [hp']⟩

/-- Strict side order, ear budgets, coordinate intervals and opposite-contact overlaps
for the eight-contact normal form. -/
structure BoundaryBounds (a b c d e f g h : ℝ) : Prop where
  anchors : EightAnchors a b c d e f g h
  ears : EarBudgets a b c d e f g h
  offsets : ∀ x ∈ cornerOffsets a b c d e f g h, 31 / 251 < x ∧ x ≤ 31657 / 55000
  spans : ∀ x ∈ sideSpans a b c d e f g h, 5115 / 31657 ≤ x ∧ x < 753 / 1000
  overlapEA : overlapBound ≤ e - a
  overlapHD : overlapBound ≤ h - d
  overlapFB : overlapBound ≤ f - b
  overlapCG : overlapBound ≤ c - g

theorem boundaryBounds_of_ears {a b c d e f g h : ℝ}
    (hA : EightAnchors a b c d e f g h) (T : EarBudgets a b c d e f g h) :
    BoundaryBounds a b c d e f g h := by
  obtain ⟨ho, hs⟩ := span_offset_ranges hA T
  obtain ⟨hEA, hHD, hFB, hCG⟩ := overlap_ranges hA T
  exact ⟨hA, T, ho, hs, hEA, hHD, hFB, hCG⟩

theorem boundaryBounds_of_min {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P)) :
    BoundaryBounds a b c d e f g h :=
  boundaryBounds_of_ears hA (earBudgets_of_min hA hmin)

theorem boundaryBounds_of_Astar {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : Astar ≤ minTriangleArea (eightConfig a b c d e f g h O P)) :
    BoundaryBounds a b c d e f g h := boundaryBounds_of_min hA (threshold_lt_Astar.le.trans hmin)

/-- All four opposite contacts overlap by strictly more than `21/250`. -/
theorem BoundaryBounds.overlap_rational {a b c d e f g h : ℝ}
    (B : BoundaryBounds a b c d e f g h) :
    21 / 250 < e - a ∧ 21 / 250 < h - d ∧ 21 / 250 < f - b ∧ 21 / 250 < c - g :=
  ⟨rational_lt_overlapBound.trans_le B.overlapEA, rational_lt_overlapBound.trans_le B.overlapHD,
    rational_lt_overlapBound.trans_le B.overlapFB, rational_lt_overlapBound.trans_le B.overlapCG⟩

private theorem strict_div_of_le_mul {t k d x : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hd₀ : 0 ≤ d) (hd : d < k) (hm : t ≤ d * x) : t / k < x := by
  have hx := pos_of_mul_pos_right (ht.trans_le hm) hd₀
  apply (div_lt_iff₀ hk).2
  rw [mul_comm x k]
  exact hm.trans_lt (mul_lt_mul_of_pos_right hd hx)

private theorem coordinate_bound {d x : ℝ} (hd : 0 ≤ d) (hh : d < 753 / 1000)
    (hm : boundaryThreshold ≤ d * x) : 31 / 251 < x := by
  have hc := strict_div_of_le_mul (by norm_num) (by norm_num) hd hh hm
  norm_num [boundaryThreshold] at hc ⊢
  exact hc

/-- Either of the last two points in the eight-contact normal form has its two coordinates
strictly between `31/251` and `220/251`. -/
theorem interior_ranges {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (i : Fin 10) (hi : 8 ≤ i.val) (hX : (eightConfig a b c d e f g h O P) i ∈ unitSquare) :
    let X := eightConfig a b c d e f g h O P i
    31 / 251 < X.1 ∧ X.1 < 220 / 251 ∧ 31 / 251 < X.2 ∧ X.2 < 220 / 251 := by
  let Q := eightConfig a b c d e f g h O P
  let X := Q i
  change 31 / 251 < X.1 ∧ X.1 < 220 / 251 ∧ 31 / 251 < X.2 ∧ X.2 < 220 / 251
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hX
  have hxi (k : Fin 10) (hk : k.val < 8) : k ≠ i := fun e₀ => by
    subst k
    omega
  have hmul {u v : Fin 10} (hu : u.val < 8) (hv : v.val < 8) (huv : u ≠ v) :
      boundaryThreshold ≤ |sarea (Q u) (Q v) X| := by
    have hm := two_le_abs (area_of_le_min hmin u v i huv (hxi v hv) (hxi u hu))
    convert hm using 1
    norm_num
  have hL : sarea (Q 7) (Q 0) X = (h - a) * X.1 := by
    change sarea (0, h) (0, a) X = _
    simp [sarea]
    ring
  have hJ : sarea (Q 1) (Q 2) X = (c - b) * X.2 := by
    change sarea (b, 0) (c, 0) X = _
    simp [sarea]
  have hR : sarea (Q 3) (Q 4) X = (e - d) * (1 - X.1) := by
    change sarea (1, d) (1, e) X = _
    simp [sarea]
    ring
  have hT : sarea (Q 5) (Q 6) X = (f - g) * (1 - X.2) := by
    change sarea (f, 1) (g, 1) X = _
    simp [sarea]
    ring
  have lowerS : ∀ t ∈ sideSpans a b c d e f g h, 0 ≤ t :=
    fun t ht => (by norm_num : (0 : ℝ) ≤ 5115 / 31657).trans (B.spans t ht).1
  have left := B.spans (h - a) (by simp [sideSpans])
  have bottom := B.spans (c - b) (by simp [sideSpans])
  have right := B.spans (e - d) (by simp [sideSpans])
  have top := B.spans (f - g) (by simp [sideSpans])
  have l₀ := lowerS (h - a) (by simp [sideSpans])
  have j₀ := lowerS (c - b) (by simp [sideSpans])
  have r₀ := lowerS (e - d) (by simp [sideSpans])
  have t₀ := lowerS (f - g) (by simp [sideSpans])
  have leftArea := hmul (u := 7) (v := 0) (by decide) (by decide) (by decide)
  have bottomArea := hmul (u := 1) (v := 2) (by decide) (by decide) (by decide)
  have rightArea := hmul (u := 3) (v := 4) (by decide) (by decide) (by decide)
  have topArea := hmul (u := 5) (v := 6) (by decide) (by decide) (by decide)
  rw [hL, abs_of_nonneg (mul_nonneg l₀ hx₀)] at leftArea
  rw [hJ, abs_of_nonneg (mul_nonneg j₀ hy₀)] at bottomArea
  rw [hR, abs_of_nonneg (mul_nonneg r₀ (sub_nonneg.mpr hx₁))] at rightArea
  rw [hT, abs_of_nonneg (mul_nonneg t₀ (sub_nonneg.mpr hy₁))] at topArea
  exact ⟨coordinate_bound l₀ left.2 leftArea,
    by linarith only [coordinate_bound r₀ right.2 rightArea],
    coordinate_bound j₀ bottom.2 bottomArea,
    by linarith only [coordinate_bound t₀ top.2 topArea]⟩

/-- When the directed interior line separates the two left contacts with the lower contact
on its negative side, the horizontal displacement is greater than `62/251`. -/
theorem op_horizontal_displacement {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hneg : sarea O P (0, a) < 0) (hpos : 0 < sarea O P (0, h)) :
    62 / 251 < P.1 - O.1 := by
  have tneg : sarea O P (0, a) ≤ -(2 * (93 / 2000)) :=
    sarea_le_of_le_min_of_neg (by norm_num) hmin 8 9 0 hneg
  have tpos : 2 * (93 / 2000) ≤ sarea O P (0, h) :=
    sarea_ge_of_le_min_of_pos (by norm_num) hmin 8 9 7 hpos
  have he : sarea O P (0, h) - sarea O P (0, a) = (h - a) * (P.1 - O.1) := by
    simp [sarea]
    ring
  have hm : 2 * boundaryThreshold ≤ (h - a) * (P.1 - O.1) := by
    dsimp [boundaryThreshold]
    linarith only [he, tneg, tpos]
  have hL := B.spans (h - a) (by simp [sideSpans])
  have hL₀ : 0 ≤ h - a := (by norm_num : (0 : ℝ) ≤ 5115 / 31657).trans hL.1
  have hdist := strict_div_of_le_mul (by norm_num) (by norm_num) hL₀ hL.2 hm
  norm_num [boundaryThreshold] at hdist ⊢
  exact hdist

end Heilbronn.Ten.EightBoundary
