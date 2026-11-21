module

public import Heilbronn.Ten.EightBoundary.LineChords
public import Heilbronn.Ten.EightBoundary.SignChamber
public import Heilbronn.Ten.EightBoundary.TriangleCaps
public import Heilbronn.Ten.Hulls.QuadrilateralSpread

/-!
# The corner-edge line class

The geometry preceding the seven tables in `n10/hand/N8_CORNER_OBLIQUE.md`:
the corner-edge line word fixes the quadrilateral containing both interior
points and the signs through its two diagonals. A reflection, half-turn
with interior relabeling, or their composition moves any oblique sign
failure to ADO.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue (labelPerm symOf symOf_sarea InPolygon)
open Heilbronn.Nine.QuadrilateralHull (InQuad ConvexQuad quadArea)

/-- Convert the literal contact coordinates and ordered interior points to the
offsets and displacement used by the asymmetric sign chamber. -/
theorem exists_ordered_chamber {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hOQ : O.1 ≤ Q.1 ∧ O.2 ≤ Q.2) :
    ∃ T : Chamber, T.points = eightConfig a b c d e f g h O Q ∧ T.Ordered := by
  let T : Chamber :=
    ⟨a, b, 1 - e, 1 - f, 1 - c, d, g, 1 - h, O.1, O.2, Q.1 - O.1, Q.2 - O.2⟩
  have he : T.points = eightConfig a b c d e f g h O Q := by
    funext i
    fin_cases i <;> apply Prod.ext <;> simp [T, Chamber.points, eightConfig]
  refine ⟨T, he, ?_⟩
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he', hg, hgf, hf⟩ := hA
  constructor
  · rw [he]
    intro i
    fin_cases i <;> first
    | exact hO.mem
    | exact hQ.mem
    | (simp [eightConfig, unitSquare]
       all_goals
         repeat' constructor <;> linarith only [ha, hah, hh, hb, hbc, hc, hd, hde, he', hg, hgf, hf])
  · dsimp [T]; linarith only [hah]
  · dsimp [T]; linarith only [hbc]
  · dsimp [T]; linarith only [hde]
  · dsimp [T]; linarith only [hgf]
  · exact hO.1
  · exact hO.2.2.1
  · dsimp [T]; linarith only [hQ.2.1]
  · dsimp [T]; linarith only [hQ.2.2.2]
  · exact sub_nonneg.mpr hOQ.1
  · exact sub_nonneg.mpr hOQ.2

/-- The four oblique signs needed in addition to the corner-edge line word. -/
def CornerObliqueSigns (P : Fin 10 → Point) : Prop :=
  0 < sarea (P 0) (P 3) (P 8) ∧ sarea (P 1) (P 6) (P 8) < 0 ∧
    0 < sarea (P 2) (P 5) (P 9) ∧ 0 < sarea (P 4) (P 7) (P 9)

/-- The sharp conclusion applies in the corner-edge line class as soon as the
four oblique signs have the candidate orientations. -/
theorem cornerFour_sharp_of_obliqueSigns {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word)
    (hsg : CornerObliqueSigns (eightConfig a b c d e f g h O Q)) :
    minTriangleArea (eightConfig a b c d e f g h O Q) ≤ Astar ∧
      (minTriangleArea (eightConfig a b c d e f g h O Q) = Astar →
        eightConfig a b c d e f g h O Q = optimalConfiguration) := by
  have hinc := cornerFour_coords_increase hA hm hw
  obtain ⟨T, he, hT⟩ := exists_ordered_chamber hA hO hQ ⟨hinc.1.le, hinc.2.le⟩
  have hp : 0 < minTriangleArea (eightConfig a b c d e f g h O Q) :=
    (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  obtain ⟨h1, h2, h3, h4⟩ := cornerFour_op_signs hp hw
  obtain ⟨h5, h6, h7, h8⟩ := hsg
  have hsign : T.Signs := by
    constructor <;> rw [he]
    exacts [h5, h6, h7, h8, h1, h2, h3, h4]
  simpa only [he] using T.minTriangleArea_le hT hsign

private theorem cornerWord_invariant_S :
    lineWordAct true false 0 LineClass.cornerFour.word = LineClass.cornerFour.word := by
  funext i
  fin_cases i <;> rfl

private theorem cornerWord_invariant_R :
    lineWordAct false true 2 LineClass.cornerFour.word = LineClass.cornerFour.word := by
  funext i
  fin_cases i <;> rfl

private theorem cornerWord_invariant_RS :
    lineWordAct true true 2 LineClass.cornerFour.word = LineClass.cornerFour.word := by
  funext i
  fin_cases i <;> rfl

/-- If the oblique signs fail, some symmetry and relabeling preserve the
corner-edge line word and make the ADO determinant negative. -/
theorem cornerFour_obliqueSigns_or_failure {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    CornerObliqueSigns (eightConfig a b c d e f g h O Q) ∨
    ∃ (a' b' c' d' e' f' g' h' : ℝ) (O' Q' : Point),
      EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare Q' ∧
      Congruent (eightConfig a' b' c' d' e' f' g' h' O' Q') (eightConfig a b c d e f g h O Q) ∧
      minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') =
        minTriangleArea (eightConfig a b c d e f g h O Q) ∧
      lineWord (octagon a' b' c' d' e' f' g' h') O' Q' = LineClass.cornerFour.word ∧
      sarea (0, a') (1, d') O' < 0 := by
  let P := eightConfig a b c d e f g h O Q
  let V := octagon a b c d e f g h
  have hpos : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have hnz := nonzero_line_at_contacts hpos
  have alt (sf flip : Bool) (r : Fin 4)
      (hw' : lineWordAct sf flip r LineClass.cornerFour.word = LineClass.cornerFour.word)
      (hneg : (if sf then -1 else 1) *
        sarea (V (labelPerm sf r 0)) (V (labelPerm sf r 3)) (if flip then Q else O) < 0) :
      ∃ (a' b' c' d' e' f' g' h' : ℝ) (O' Q' : Point),
        EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare Q' ∧
        Congruent (eightConfig a' b' c' d' e' f' g' h' O' Q') P ∧
        minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') = minTriangleArea P ∧
        lineWord (octagon a' b' c' d' e' f' g' h') O' Q' = LineClass.cornerFour.word ∧
        sarea (0, a') (1, d') O' < 0 := by
    obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hv, hcfg⟩ :=
      eightConfig_symmetry sf flip r (O := O) (Q := Q) hA
    let φ := symOf sf r
    let O' := φ.apply (if flip then Q else O)
    let Q' := φ.apply (if flip then O else Q)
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
    refine ⟨a', b', c', d', e', f', g', h', O', Q', hA', hO', hQ', ?_, ?_, ?_, ?_⟩
    · refine ⟨φ, σ.symm, fun i => ?_⟩
      rw [hcfg]
      change φ.apply (P (σ (σ.symm i))) = φ.apply (P i)
      rw [σ.apply_symm_apply]
    · rw [hcfg, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
    · rw [show O' = φ.apply (if flip then Q else O) from rfl,
        show Q' = φ.apply (if flip then O else Q) from rfl, lineWord_transform hnz sf flip r hv, hw]
      exact hw'
    · change 0 > sarea (octagon a' b' c' d' e' f' g' h' 0)
        (octagon a' b' c' d' e' f' g' h' 3) (φ.apply (if flip then Q else O))
      rw [hv 0, hv 3, symOf_sarea]
      exact hneg
  rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hpos 0 3 8) with had | had
  · exact Or.inr ⟨a, b, c, d, e, f, g, h, O, Q, hA, hO, hQ,
      ⟨⟨false, false, false⟩, Equiv.refl _, fun i => by simp [SquareSymmetry.apply]⟩,
      rfl, hw, had⟩
  rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hpos 1 6 8) with hbg | hbg
  · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hpos 2 5 9) with hcf | hcf
    · right
      apply alt true true 2 cornerWord_invariant_RS
      change (-1 : ℝ) * sarea (P 5) (P 2) (P 9) < 0
      rw [sarea_swap₁₂]
      linarith only [hcf]
    · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hpos 4 7 9) with heh | heh
      · right
        apply alt false true 2 cornerWord_invariant_R
        change (1 : ℝ) * sarea (P 4) (P 7) (P 9) < 0
        simpa only [one_mul] using heh
      · exact Or.inl ⟨had, hbg, hcf, heh⟩
  · right
    apply alt true false 0 cornerWord_invariant_S
    change (-1 : ℝ) * sarea (P 1) (P 6) (P 8) < 0
    linarith only [hbg]


/-! ### Arc and diagonal signs -/

private theorem chord_pos_of_same_line_side {O Q A B C X : Point}
    (hΔ : 0 < sarea A B C) (hAB : 0 < sarea A B X) (hBC : 0 < sarea B C X)
    (hA : 0 < sarea O Q A) (hB : 0 < sarea O Q B) (hC : 0 < sarea O Q C)
    (hline : sarea O Q X = 0) : 0 < sarea A C X := by
  by_contra! h
  have hCA : 0 ≤ sarea C A X := by rw [sarea_swap₁₂]; exact neg_nonneg.mpr h
  obtain ⟨α, β, γ, ha, hb, hc, hsum, hX⟩ :=
    exists_bary_of_mem_convexHull (mem_convexHull_of_sarea hΔ hBC.le hCA hAB.le)
  have hsum' : α * sarea O Q A + β * sarea O Q B + γ * sarea O Q C = 0 := by
    conv_rhs => rw [← hline, hX]
    simp only [sarea]
    linear_combination (-(Q.1 - O.1) * O.2 + (Q.2 - O.2) * O.1) * hsum
  let ε := min (sarea O Q A) (min (sarea O Q B) (sarea O Q C))
  have hε : 0 < ε := lt_min hA (lt_min hB hC)
  have ha' : α * ε ≤ α * sarea O Q A := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have hb' : β * ε ≤ β * sarea O Q B :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hb
  have hc' : γ * ε ≤ γ * sarea O Q C :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hc
  have hmul : ε * (α + β + γ) = ε := by rw [hsum, mul_one]
  linarith only [hsum', hε, ha', hb', hc', hmul]

private theorem arc_chords {O Q A B C D X : Point}
    (ha : 0 < sarea A B C) (hb : 0 < sarea A C D) (hc : 0 < sarea B C D)
    (hAB : 0 < sarea A B X) (hBC : 0 < sarea B C X) (hCD : 0 < sarea C D X)
    (hA : 0 < sarea O Q A) (hB : 0 < sarea O Q B) (hC : 0 < sarea O Q C)
    (hD : 0 < sarea O Q D) (hline : sarea O Q X = 0) :
    0 < sarea A C X ∧ 0 < sarea B D X ∧ 0 < sarea A D X := by
  have hAC := chord_pos_of_same_line_side ha hAB hBC hA hB hC hline
  exact ⟨hAC, chord_pos_of_same_line_side hc hBC hCD hB hC hD hline,
    chord_pos_of_same_line_side hb hAC hCD hA hC hD hline⟩

/-- Both interior points are to the left of each forward chord of the
ordered boundary arcs B,C,D,E and F,G,H,A. -/
structure CornerArcSigns (V : Fin 8 → Point) (O Q : Point) : Prop where
  negativeArc : ∀ i j : Fin 4, i < j →
    0 < sarea (V (![1, 2, 3, 4] i)) (V (![1, 2, 3, 4] j)) O ∧
    0 < sarea (V (![1, 2, 3, 4] i)) (V (![1, 2, 3, 4] j)) Q
  positiveArc : ∀ i j : Fin 4, i < j →
    0 < sarea (V (![5, 6, 7, 0] i)) (V (![5, 6, 7, 0] j)) O ∧
    0 < sarea (V (![5, 6, 7, 0] i)) (V (![5, 6, 7, 0] j)) Q

theorem cornerFour_arcSigns {V : Fin 8 → Point} {O Q : Point}
    (hV : IsConvexPolygon V)
    (hO : InPolygon V O) (hQ : InPolygon V Q)
    (hw : lineWord V O Q = LineClass.cornerFour.word)
    (hnz : ∀ i, sarea O Q (V i) ≠ 0) : CornerArcSigns V O Q := by
  have hp (i : Fin 8) (hi : LineClass.cornerFour.word i = true) : 0 < sarea O Q (V i) :=
    lineWord_true.1 ((congrFun hw i).trans hi)
  have hn (i : Fin 8) (hi : LineClass.cornerFour.word i = false) : 0 < sarea Q O (V i) := by
    rw [sarea_swap₁₂]
    exact neg_pos.mpr ((lineWord_false (hnz i)).1 ((congrFun hw i).trans hi))
  have pos {X : Point} (hX : InPolygon V X) (hline : sarea O Q X = 0) :=
    arc_chords (hV 5 6 7 (by decide) (by decide))
      (by rw [sarea_cycle (V 0) (V 5) (V 7)]; exact hV 0 5 7 (by decide) (by decide) :
        0 < sarea (V 5) (V 7) (V 0))
      (by rw [sarea_cycle]; exact hV 0 6 7 (by decide) (by decide) :
        0 < sarea (V 6) (V 7) (V 0))
      (hX 5) (hX 6) (hX 7) (hp 5 rfl) (hp 6 rfl) (hp 7 rfl) (hp 0 rfl) hline
  have neg {X : Point} (hX : InPolygon V X) (hline : sarea Q O X = 0) :=
    arc_chords (hV 1 2 3 (by decide) (by decide))
      (hV 1 3 4 (by decide) (by decide)) (hV 2 3 4 (by decide) (by decide))
      (hX 1) (hX 2) (hX 3) (hn 1 rfl) (hn 2 rfl) (hn 3 rfl) (hn 4 rfl) hline
  obtain ⟨n₁, n₂, n₃⟩ := neg hO (sarea_self₂₃ Q O)
  obtain ⟨n₁', n₂', n₃'⟩ := neg hQ (sarea_self₁₃ Q O)
  obtain ⟨p₁, p₂, p₃⟩ := pos hO (sarea_self₁₃ O Q)
  obtain ⟨p₁', p₂', p₃'⟩ := pos hQ (sarea_self₂₃ O Q)
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exacts [⟨hO 1, hQ 1⟩, ⟨n₁, n₁'⟩, ⟨n₃, n₃'⟩,
      ⟨hO 2, hQ 2⟩, ⟨n₂, n₂'⟩, ⟨hO 3, hQ 3⟩]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exacts [⟨hO 5, hQ 5⟩, ⟨p₁, p₁'⟩, ⟨p₃, p₃'⟩,
      ⟨hO 6, hQ 6⟩, ⟨p₂, p₂'⟩, ⟨hO 7, hQ 7⟩]

private theorem no_two_in_cap_triangle {P : Fin 10 → Point}
    (hm : 93 / 2000 ≤ minTriangleArea P)
    (i j k : Fin 10) (hinj : Function.Injective ![i, j, k, 8, 9])
    (hcap : sarea (P i) (P j) (P k) < 69 / 100)
    (hO : InTriangle (P 8) (P i) (P j) (P k))
    (hQ : InTriangle (P 9) (P i) (P j) (P k)) : False := by
  have sub : 93 / 2000 ≤ minTriangleArea ![P i, P j, P k, P 8, P 9] :=
    min_sub hm _ _ (by decide) hinj (by intro l; fin_cases l <;> rfl)
  have hγ := twoInteriorPointLemma (P i) (P j) (P k) (P 8) (P 9)
    (Or.inl hO) (Or.inl hQ) _ (by norm_num) sub
  rw [triangleArea_eq, abs_of_pos (inTri_pos hO)] at hγ
  have hroot : (12 / 7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hγ, hcap, hroot]

/-- The difference of chord values along OQ is the difference of the corresponding line signs. -/
private theorem sarea_chord_difference (I J O Q : Point) :
    sarea I J Q - sarea I J O = sarea I O Q - sarea J O Q := by
  simpa only [sarea_cycle I O Q, sarea_cycle J O Q] using chord_change I J O Q

/-- In the corner-edge class both interior points are inside ABEF and lie
on opposite sides of its two diagonals, in the indicated order. -/
structure CornerDiagonalSigns (P : Fin 10 → Point) : Prop where
  inO : InQuad (P 8) (P 0) (P 1) (P 4) (P 5)
  inP : InQuad (P 9) (P 0) (P 1) (P 4) (P 5)
  aeo : sarea (P 0) (P 4) (P 8) < 0
  aep : 0 < sarea (P 0) (P 4) (P 9)
  bfo : 0 < sarea (P 1) (P 5) (P 8)
  bfp : sarea (P 1) (P 5) (P 9) < 0

theorem cornerFour_diagonalSigns {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    CornerDiagonalSigns (eightConfig a b c d e f g h O Q) := by
  let P := eightConfig a b c d e f g h O Q
  have hpos : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have hnz := nonzero_line_at_contacts hpos
  have hiO := eightConfig_first_inPolygon hA hO hm
  have hiQ := eightConfig_second_inPolygon hA hQ hm
  have harc := cornerFour_arcSigns (octagon_convex hA) hiO hiQ hw hnz
  have hox : InQuad (P 8) (P 0) (P 1) (P 4) (P 5) :=
    ⟨hiO 0, (harc.negativeArc 0 3 (by decide)).1, hiO 4, (harc.positiveArc 0 3 (by decide)).1⟩
  have hpx : InQuad (P 9) (P 0) (P 1) (P 4) (P 5) :=
    ⟨hiQ 0, (harc.negativeArc 0 3 (by decide)).2, hiQ 4, (harc.positiveArc 0 3 (by decide)).2⟩
  obtain ⟨hAo, hBo, hEo, hFo⟩ := cornerFour_op_signs hpos hw
  have hAE : sarea (P 0) (P 4) (P 8) < sarea (P 0) (P 4) (P 9) := by
    have h := sarea_chord_difference (P 0) (P 4) (P 8) (P 9)
    change 0 < sarea (P 0) (P 8) (P 9) at hAo
    change sarea (P 4) (P 8) (P 9) < 0 at hEo
    linarith only [h, hAo, hEo]
  have hBF : sarea (P 1) (P 5) (P 9) < sarea (P 1) (P 5) (P 8) := by
    have h := sarea_chord_difference (P 1) (P 5) (P 8) (P 9)
    change sarea (P 1) (P 8) (P 9) < 0 at hBo
    change 0 < sarea (P 5) (P 8) (P 9) at hFo
    linarith only [h, hBo, hFo]
  have capAEF := sarea_AEF_lt hA hm
  obtain ⟨_, _, capABE, capBEF, _, _, capABF⟩ := sarea_symmetry_caps hA hm
  refine ⟨hox, hpx, ?_, ?_, ?_, ?_⟩
  · by_contra! hn
    have hn' := lt_of_le_of_ne hn (Ne.symm (sarea_ne_zero_of_min_pos hpos 0 4 8))
    exact no_two_in_cap_triangle hm 0 4 5 (by decide) capAEF
      ⟨hn', hox.2.2.1, hox.2.2.2⟩ ⟨hn'.trans hAE, hpx.2.2.1, hpx.2.2.2⟩
  · by_contra! hn
    have hn' := lt_of_le_of_ne hn (sarea_ne_zero_of_min_pos hpos 0 4 9)
    exact no_two_in_cap_triangle hm 0 1 4 (by decide) capABE
      ⟨hox.1, hox.2.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr (hAE.trans hn')⟩
      ⟨hpx.1, hpx.2.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr hn'⟩
  · by_contra! hn
    have hn' := lt_of_le_of_ne hn (sarea_ne_zero_of_min_pos hpos 1 5 8)
    exact no_two_in_cap_triangle hm 1 4 5 (by decide) capBEF
      ⟨hox.2.1, hox.2.2.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr hn'⟩
      ⟨hpx.2.1, hpx.2.2.1, by rw [sarea_swap₁₂]; exact neg_pos.mpr (hBF.trans hn')⟩
  · by_contra! hn
    have hn' := lt_of_le_of_ne hn (Ne.symm (sarea_ne_zero_of_min_pos hpos 1 5 9))
    exact no_two_in_cap_triangle hm 0 1 5 (by decide) capABF
      ⟨hox.1, hn'.trans hBF, hox.2.2.2⟩ ⟨hpx.1, hn', hpx.2.2.2⟩


/-! ### Four side caps -/

/-- The four directed cap-chord signs forced by side-cap capacity one. -/
structure CornerSideSigns (P : Fin 10 → Point) : Prop where
  adp : 0 < sarea (P 0) (P 3) (P 9)
  bgp : sarea (P 1) (P 6) (P 9) < 0
  cfo : 0 < sarea (P 2) (P 5) (P 8)
  eho : 0 < sarea (P 4) (P 7) (P 8)

theorem cornerFour_sideSigns {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    CornerSideSigns (eightConfig a b c d e f g h O Q) := by
  let P := eightConfig a b c d e f g h O Q
  let V := octagon a b c d e f g h
  have hpos : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have hnz := nonzero_line_at_contacts hpos
  have hp (i : Fin 8) (hi : LineClass.cornerFour.word i = true) : 0 < sarea (V i) O Q := by
    rw [← sarea_cycle]
    exact lineWord_true.1 ((congrFun hw i).trans hi)
  have hn (i : Fin 8) (hi : LineClass.cornerFour.word i = false) : sarea (V i) O Q < 0 := by
    rw [← sarea_cycle]
    exact (lineWord_false (hnz i)).1 ((congrFun hw i).trans hi)
  have hiO := eightConfig_first_inPolygon hA hO hm
  have hiQ := eightConfig_second_inPolygon hA hQ hm
  constructor
  · by_contra! hs
    have hQ' : 0 ≤ sarea (V 3) (V 0) Q := by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hs
    have hO' : 0 ≤ sarea (V 3) (V 0) O := by
      linarith only [sarea_chord_difference (V 3) (V 0) O Q, hn 3 rfl, hp 0 rfl, hQ']
    exact not_two_in_same_side_cap_rotated hA hm 1
      ⟨(hiO 2).le, hO', (hiO 0).le, (hiO 1).le⟩
      ⟨(hiQ 2).le, hQ', (hiQ 0).le, (hiQ 1).le⟩
  · by_contra! hs
    have hQ' : 0 ≤ sarea (V 1) (V 6) Q := hs
    have hO' : 0 ≤ sarea (V 1) (V 6) O := by
      linarith only [sarea_chord_difference (V 1) (V 6) O Q, hn 1 rfl, hp 6 rfl, hQ']
    exact not_two_in_same_side_cap_rotated hA hm 0
      ⟨(hiO 0).le, hO', (hiO 6).le, (hiO 7).le⟩
      ⟨(hiQ 0).le, hQ', (hiQ 6).le, (hiQ 7).le⟩
  · by_contra! hs
    have hO' : 0 ≤ sarea (V 5) (V 2) O := by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hs
    have hQ' : 0 ≤ sarea (V 5) (V 2) Q := by
      linarith only [sarea_chord_difference (V 5) (V 2) O Q, hp 5 rfl, hn 2 rfl, hO']
    exact not_two_in_same_side_cap_rotated hA hm 2
      ⟨(hiO 4).le, hO', (hiO 2).le, (hiO 3).le⟩
      ⟨(hiQ 4).le, hQ', (hiQ 2).le, (hiQ 3).le⟩
  · by_contra! hs
    have hO' : 0 ≤ sarea (V 7) (V 4) O := by rw [sarea_swap₁₂]; exact neg_nonneg.mpr hs
    have hQ' : 0 ≤ sarea (V 7) (V 4) Q := by
      linarith only [sarea_chord_difference (V 7) (V 4) O Q, hp 7 rfl, hn 4 rfl, hO']
    exact not_two_in_same_side_cap_rotated hA hm 3
      ⟨(hiO 6).le, hO', (hiO 4).le, (hiO 5).le⟩
      ⟨(hiQ 6).le, hQ', (hiQ 4).le, (hiQ 5).le⟩

/-- The coordinate gaps of the corner-edge representative are each at least
twice the doubled-area threshold. -/
theorem cornerFour_coordinate_gaps {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    2 * boundaryThreshold ≤ Q.1 - O.1 ∧ 2 * boundaryThreshold ≤ Q.2 - O.2 := by
  have s0 : (0 : ℝ) < 93 / 2000 := by norm_num
  obtain ⟨hsA, hsB, hsE, hsF⟩ := cornerFour_op_signs (s0.trans_le hm) hw
  have bA := sarea_ge_of_le_min_of_pos s0 hm 0 8 9 hsA
  have bB := sarea_le_of_le_min_of_neg s0 hm 1 8 9 hsB
  have bE := sarea_le_of_le_min_of_neg s0 hm 4 8 9 hsE
  have bF := sarea_ge_of_le_min_of_pos s0 hm 5 8 9 hsF
  change 2 * (93 / 2000) ≤ sarea (0, a) O Q at bA
  change sarea (b, 0) O Q ≤ -(2 * (93 / 2000)) at bB
  change sarea (1, e) O Q ≤ -(2 * (93 / 2000)) at bE
  change 2 * (93 / 2000) ≤ sarea (f, 1) O Q at bF
  obtain ⟨hi, hj⟩ := cornerFour_coords_increase hA hm hw
  obtain ⟨hae, _, hbf, _⟩ := (boundaryBounds_of_min hA hm).overlap_rational
  have hk : 0 ≤ (e - a) * (Q.1 - O.1) := mul_nonneg (by linarith) (sub_nonneg.mpr hi.le)
  have hl : 0 ≤ (f - b) * (Q.2 - O.2) := mul_nonneg (by linarith) (sub_nonneg.mpr hj.le)
  simp only [boundaryThreshold]
  unfold sarea at bA bB bE bF
  constructor
  · linarith only [bB, bF, hl]
  · linarith only [bA, bE, hk]


/-! ### Sharp diagonal spread -/

/-- The two sharp spread inequalities supplied to the corner-oblique tables. -/
theorem cornerFour_spreads {a b c d e f g h : ℝ} {O Q : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hQ : InOpenSquare Q)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q))
    (hw : lineWord (octagon a b c d e f g h) O Q = LineClass.cornerFour.word) :
    6 * boundaryThreshold + ((Q.1 - O.1) - (f - b) * (Q.2 - O.2)) ≤ 1 - (e - a) * (f - b) ∧
    6 * boundaryThreshold + ((Q.2 - O.2) - (e - a) * (Q.1 - O.1)) ≤ 1 - (e - a) * (f - b) := by
  let V := octagon a b c d e f g h
  let P := eightConfig a b c d e f g h O Q
  let W := 2 * quadArea (V 0) (V 1) (V 4) (V 5)
  have hV := octagon_convex hA
  have hQuad : ConvexQuad (V 0) (V 1) (V 4) (V 5) :=
    ⟨hV 0 1 4 (by decide) (by decide), hV 1 4 5 (by decide) (by decide),
      by rw [sarea_cycle]; exact hV 0 4 5 (by decide) (by decide),
      by rw [sarea_cycle (V 1) (V 5) (V 0), sarea_cycle (V 0) (V 1) (V 5)]
         exact hV 0 1 5 (by decide) (by decide)⟩
  have hQuad' : ConvexQuad (V 1) (V 4) (V 5) (V 0) :=
    ⟨hQuad.2.1, hQuad.2.2.1, hQuad.2.2.2, hQuad.1⟩
  have hW : W = 1 - (e - a) * (f - b) := by
    change 2 * quadArea (0, a) (b, 0) (1, e) (f, 1) = _
    unfold quadArea sarea
    ring
  have hW' : 2 * quadArea (V 1) (V 4) (V 5) (V 0) = W := by
    unfold W quadArea sarea
    ring
  have hWpos : 0 < W := mul_pos (by norm_num) hQuad.quadArea_pos
  obtain ⟨hea, _, hfb, _⟩ := (boundaryBounds_of_min hA hm).overlap_rational
  have hWle : W ≤ 1 := by
    rw [hW]
    have h := mul_nonneg (show 0 ≤ e - a by linarith only [hea]) (show 0 ≤ f - b by linarith only [hfb])
    linarith only [h]
  have hratio : 1 / 11 ≤ boundaryThreshold / W := by
    rw [le_div_iff₀ hWpos]
    unfold boundaryThreshold
    linarith only [hWle]
  have hratio' : 1 / 11 ≤ boundaryThreshold / (2 * quadArea (V 1) (V 4) (V 5) (V 0)) := by
    rwa [hW']
  have hs : 0 < boundaryThreshold := by norm_num [boundaryThreshold]
  have hm₀ : boundaryThreshold / 2 ≤ minTriangleArea P := by convert hm using 1; norm_num [boundaryThreshold]
  have hmin : boundaryThreshold / 2 ≤ minTriangleArea ![V 0, V 1, V 4, V 5, O, Q] :=
    min_sub hm₀ _ ![0, 1, 4, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hmin' : boundaryThreshold / 2 ≤ minTriangleArea ![V 1, V 4, V 5, V 0, O, Q] :=
    min_sub hm₀ _ ![1, 4, 5, 0, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have D := cornerFour_diagonalSigns hA hO hQ hm hw
  have hx : sarea (V 1) (V 5) O * sarea (V 1) (V 5) Q < 0 := mul_neg_of_pos_of_neg D.bfo D.bfp
  have hy : sarea (V 0) (V 4) O * sarea (V 0) (V 4) Q < 0 := mul_neg_of_neg_of_pos D.aeo D.aep
  have hy' : sarea (V 4) (V 0) O * sarea (V 4) (V 0) Q < 0 := by
    rw [sarea_swap₁₂ (V 0), sarea_swap₁₂ (V 0), neg_mul_neg]
    exact hy
  have hO' : InQuad O (V 1) (V 4) (V 5) (V 0) :=
    ⟨D.inO.2.1, D.inO.2.2.1, D.inO.2.2.2, D.inO.1⟩
  have hQ' : InQuad Q (V 1) (V 4) (V 5) (V 0) :=
    ⟨D.inP.2.1, D.inP.2.2.1, D.inP.2.2.2, D.inP.1⟩
  have bf := (QuadrilateralSpread.abs_diagonal_spread hs hQuad D.inO D.inP hx hy hmin).2 hratio
  have ae := (QuadrilateralSpread.abs_diagonal_spread hs hQuad' hO' hQ' hy' hx hmin').2 hratio'
  change 6 * boundaryThreshold + |sarea (V 5) O Q - sarea (V 1) O Q| ≤ W at bf
  rw [hW', hW] at ae
  rw [hW] at bf
  obtain ⟨hAo, hBo, hEo, hFo⟩ := cornerFour_op_signs
    ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm) hw
  have e₁ : sarea (V 5) O Q - sarea (V 1) O Q = (Q.1 - O.1) - (f - b) * (Q.2 - O.2) := by
    change sarea (f, 1) O Q - sarea (b, 0) O Q = _
    unfold sarea
    ring
  have e₂ : sarea (V 0) O Q - sarea (V 4) O Q = (Q.2 - O.2) - (e - a) * (Q.1 - O.1) := by
    change sarea (0, a) O Q - sarea (1, e) O Q = _
    unfold sarea
    ring
  have bfp : 0 < sarea (V 5) O Q - sarea (V 1) O Q := sub_pos.mpr (hBo.trans hFo)
  have aep : 0 < sarea (V 0) O Q - sarea (V 4) O Q := sub_pos.mpr (hEo.trans hAo)
  rw [abs_of_pos bfp, e₁] at bf
  rw [abs_of_pos aep, e₂] at ae
  exact ⟨bf, ae⟩

/-! ### The seven oblique branches -/

/-- Signs of the remaining three oblique triangles in the manuscript's row order.
The first row leaves EHP unrestricted. -/
def CornerObliqueRow (P : Fin 10 → Point) : Fin 7 → Prop :=
  let bgo := sarea (P 1) (P 6) (P 8)
  let cfp := sarea (P 2) (P 5) (P 9)
  let ehp := sarea (P 4) (P 7) (P 9)
  ![0 < bgo ∧ 0 < cfp,
    0 < bgo ∧ cfp < 0 ∧ 0 < ehp,
    0 < bgo ∧ cfp < 0 ∧ ehp < 0,
    bgo < 0 ∧ 0 < cfp ∧ 0 < ehp,
    bgo < 0 ∧ 0 < cfp ∧ ehp < 0,
    bgo < 0 ∧ cfp < 0 ∧ 0 < ehp,
    bgo < 0 ∧ cfp < 0 ∧ ehp < 0]

theorem cornerObliqueRow_exhaustive {P : Fin 10 → Point} (hm : 0 < minTriangleArea P) :
    ∃ r, CornerObliqueRow P r := by
  rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 1 6 8) with hb | hb
  · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 2 5 9) with hc | hc
    · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 4 7 9) with he | he
      · exact ⟨6, hb, hc, he⟩
      · exact ⟨5, hb, hc, he⟩
    · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 4 7 9) with he | he
      · exact ⟨4, hb, hc, he⟩
      · exact ⟨3, hb, hc, he⟩
  · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 2 5 9) with hc | hc
    · rcases lt_or_gt_of_ne (sarea_ne_zero_of_min_pos hm 4 7 9) with he | he
      · exact ⟨2, hb, hc, he⟩
      · exact ⟨1, hb, hc, he⟩
    · exact ⟨0, hb, hc⟩

end Heilbronn.Ten.EightBoundary
