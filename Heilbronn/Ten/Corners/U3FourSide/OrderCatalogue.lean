module

public import Heilbronn.Ten.Corners.U3FourSide.Setting

/-!
# The order catalogue for five horizontally sorted points

The signs of the ten determinants are a finite datum. Two identities on
each ordered quadruple give the implications checked in the catalogue.
Its conclusions describe a triangle with two interior vertices, a
quadrilateral with one interior vertex, or one of the eight pentagon
cycles.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3FourSide

private def triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
    (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

private def tripleIndex (a b c : Fin 5) : Fin 10 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 0
  | 0, 1, 3 => 1
  | 0, 1, 4 => 2
  | 0, 2, 3 => 3
  | 0, 2, 4 => 4
  | 0, 3, 4 => 5
  | 1, 2, 3 => 6
  | 1, 2, 4 => 7
  | 1, 3, 4 => 8
  | 2, 3, 4 => 9
  | _, _, _ => 0

private def orientation (sign : Fin 10 → Bool) (a b c : Fin 5) : Bool :=
  if a < b then
    if b < c then sign (tripleIndex a b c)
    else if a < c then !(sign (tripleIndex a c b))
    else sign (tripleIndex c a b)
  else
    if a < c then !(sign (tripleIndex b a c))
    else if b < c then sign (tripleIndex b c a)
    else !(sign (tripleIndex c b a))

/-- The three middle-vertex choices, with the chosen label first and the
other two labels in increasing order. -/
def middleVertices (i : Fin 3) : Fin 5 × Fin 5 × Fin 5 :=
  ![(1, 2, 3), (2, 1, 3), (3, 1, 2)] i

private def quadruples : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  ![(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)]

private def valid (sign : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5,
    let (a, b, c, d) := quadruples i
    let p := orientation sign a b c
    let q := orientation sign a b d
    let r := orientation sign a c d
    let s := orientation sign b c d
    (p = s → q = p ∧ r = p) ∧ (q ≠ r → p = q ∧ s = r)

private instance (sign : Fin 10 → Bool) : Decidable (valid sign) := by
  unfold valid
  infer_instance

private def triangleCase (sign : Fin 10 → Bool) : Prop :=
  ∃ i : Fin 3, ∃ dir : Bool,
    let (a, b, c) := middleVertices i
    let p := orientation sign
    p 0 a 4 = dir ∧ p 0 a b = dir ∧ p a 4 b = dir ∧ p 4 0 b = dir ∧
      p 0 a c = dir ∧ p a 4 c = dir ∧ p 4 0 c = dir

private instance (sign : Fin 10 → Bool) : Decidable (triangleCase sign) := by
  unfold triangleCase
  infer_instance

private def quadCase (sign : Fin 10 → Bool) : Prop :=
  ∃ i : Fin 3, ∃ secondOrder dir : Bool,
    let (x, b, c) := middleVertices i
    let d := if secondOrder then (4 : Fin 5) else c
    let e := if secondOrder then c else 4
    let p := orientation sign
    p 0 b x = dir ∧ p b d x = dir ∧ p d e x = dir ∧ p e 0 x = dir

private instance (sign : Fin 10 → Bool) : Decidable (quadCase sign) := by
  unfold quadCase
  infer_instance

private def chainCase (sign : Fin 10 → Bool) : Prop :=
  ∃ dir : Bool,
    let p := orientation sign
    p 0 1 2 = dir ∧ p 1 2 3 = dir ∧ p 2 3 4 = dir

private instance (sign : Fin 10 → Bool) : Decidable (chainCase sign) := by
  unfold chainCase
  infer_instance

/-- The label of a given vertex in one of the six split pentagon cycles. -/
def checkedIndex (o : Fin 6) (i : Fin 5) : Fin 5 :=
  ⟨((checkedOrders o)[i.val]?).getD 0 % 5, Nat.mod_lt _ (by decide)⟩

private def splitCase (sign : Fin 10 → Bool) : Prop :=
  ∃ o : Fin 6, ∀ i : Fin 10,
    let (a, b, c) := triples i
    orientation sign (checkedIndex o a) (checkedIndex o b) (checkedIndex o c) = true

private instance (sign : Fin 10 → Bool) : Decidable (splitCase sign) := by
  unfold splitCase
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite_catalogue (sign : Fin 10 → Bool) :
    valid sign → triangleCase sign ∨ quadCase sign ∨ chainCase sign ∨ splitCase sign := by
  have full : ∀ b : Fin 10 → Bool,
      valid b → triangleCase b ∨ quadCase b ∨ chainCase b ∨ splitCase b := by
    decide +kernel
  exact full sign

private noncomputable def signsOf (V : Fin 5 → Point) (i : Fin 10) : Bool :=
  let (a, b, c) := triples i
  decide (0 < sarea (V a) (V b) (V c))

private theorem sorted_triple (a b c : Fin 5) (hab : a < b) (hbc : b < c) :
    triples (tripleIndex a b c) = (a, b, c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | rfl | (norm_num [Fin.lt_def] at hab; done) | norm_num [Fin.lt_def] at hbc

private theorem sorted_sign (V : Fin 5 → Point) (a b c : Fin 5) (hab : a < b) (hbc : b < c) :
    signsOf V (tripleIndex a b c) = decide (0 < sarea (V a) (V b) (V c)) := by
  unfold signsOf
  rw [sorted_triple a b c hab hbc]

private theorem orientation_sign (V : Fin 5 → Point)
    (hn : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → sarea (V a) (V b) (V c) ≠ 0)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orientation (signsOf V) a b c = true ↔ 0 < sarea (V a) (V b) (V c) := by
  have h := hn a b c hab hbc hac
  have op : (!(decide (0 < -sarea (V a) (V b) (V c)))) = true ↔
      0 < sarea (V a) (V b) (V c) := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · simp [hneg.not_gt, neg_pos.mpr hneg]
    · simp [hpos, not_lt.mpr (neg_nonpos.mpr hpos.le)]
  unfold orientation
  by_cases pab : a < b
  · rw [ite_eq_left pab]
    by_cases pbc : b < c
    · simp [pbc, sorted_sign V a b c pab pbc]
    · rw [ite_eq_right pbc]
      by_cases pac : a < c
      · have pcb : c < b := lt_of_le_of_ne (le_of_not_gt pbc) hbc.symm
        rw [ite_eq_left pac, sorted_sign V a c b pac pcb, sarea_swap₂₃]
        exact op
      · have pca : c < a := lt_of_le_of_ne (le_of_not_gt pac) hac.symm
        rw [ite_eq_right pac, sorted_sign V c a b pca pab, sarea_cycle (V c) (V a) (V b)]
        simp
  · rw [ite_eq_right pab]
    have pba : b < a := lt_of_le_of_ne (le_of_not_gt pab) hab.symm
    by_cases pac : a < c
    · rw [ite_eq_left pac, sorted_sign V b a c pba pac, sarea_swap₁₂]
      exact op
    · rw [ite_eq_right pac]
      have pca : c < a := lt_of_le_of_ne (le_of_not_gt pac) hac.symm
      by_cases pbc : b < c
      · rw [ite_eq_left pbc, sorted_sign V b c a pbc pca, sarea_cycle (V a) (V b) (V c)]
        simp
      · have pcb : c < b := lt_of_le_of_ne (le_of_not_gt pbc) hbc.symm
        rw [ite_eq_right pbc, sorted_sign V c b a pcb pba, sarea_swap₁₃]
        exact op

private theorem orientation_neg (V : Fin 5 → Point)
    (hn : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → sarea (V a) (V b) (V c) ≠ 0)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orientation (signsOf V) a b c = false ↔ sarea (V a) (V b) (V c) < 0 := by
  rw [← Bool.not_eq_true, orientation_sign V hn a b c hab hbc hac, not_lt]
  exact le_iff_lt_or_eq.trans ⟨fun h => h.resolve_right (hn a b c hab hbc hac),
    fun h => Or.inl h⟩

private theorem valid_on_quad (V : Fin 5 → Point) (hx : StrictMono fun i => (V i).1)
    (a b c d : Fin 5) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let p := orientation (signsOf V) a b c
    let q := orientation (signsOf V) a b d
    let r := orientation (signsOf V) a c d
    let s := orientation (signsOf V) b c d
    (p = s → q = p ∧ r = p) ∧ (q ≠ r → p = q ∧ s = r) := by
  have b0 : 0 < (V b).1 - (V a).1 := sub_pos.mpr (hx hab)
  have c0 : 0 < (V c).1 - (V b).1 := sub_pos.mpr (hx hbc)
  have d0 : 0 < (V d).1 - (V c).1 := sub_pos.mpr (hx hcd)
  have cb0 : 0 < (V c).1 - (V a).1 := sub_pos.mpr (hx (hab.trans hbc))
  have dc0 : 0 < (V d).1 - (V b).1 := sub_pos.mpr (hx (hbc.trans hcd))
  have da0 : 0 < (V d).1 - (V a).1 := sub_pos.mpr (hx (hab.trans (hbc.trans hcd)))
  let p := sarea (V a) (V b) (V c)
  let q := sarea (V a) (V b) (V d)
  let r := sarea (V a) (V c) (V d)
  let s := sarea (V b) (V c) (V d)
  have eqQ : ((V c).1 - (V b).1) * q =
      ((V d).1 - (V b).1) * p + ((V b).1 - (V a).1) * s := by
    unfold p q s sarea
    ring
  have eqR : ((V c).1 - (V b).1) * r =
      ((V d).1 - (V c).1) * p + ((V c).1 - (V a).1) * s := by
    unfold p r s sarea
    ring
  have eqP : ((V d).1 - (V a).1) * p =
      ((V c).1 - (V a).1) * q - ((V b).1 - (V a).1) * r := by
    unfold p q r sarea
    ring
  have eqS : ((V d).1 - (V a).1) * s =
      ((V d).1 - (V b).1) * r - ((V d).1 - (V c).1) * q := by
    unfold q r s sarea
    ring
  have sign (a b c : Fin 5) (ab : a < b) (bc : b < c) :
      orientation (signsOf V) a b c = decide (0 < sarea (V a) (V b) (V c)) := by
    simp [orientation, ab, bc, sorted_sign V a b c ab bc]
  change (_ → _ ∧ _) ∧ (_ → _ ∧ _)
  simp only [sign a b c hab hbc, sign a b d hab (hbc.trans hcd),
    sign a c d (hab.trans hbc) hcd, sign b c d hbc hcd]
  change (decide (0 < p) = decide (0 < s) → decide (0 < q) = decide (0 < p) ∧
      decide (0 < r) = decide (0 < p)) ∧
    (decide (0 < q) ≠ decide (0 < r) → decide (0 < p) = decide (0 < q) ∧
      decide (0 < s) = decide (0 < r))
  have qp {n t : ℝ} (hn : 0 < n) (ht : 0 < n * t) : 0 < t := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn.le h)) ht
  have qn {n t : ℝ} (hn : 0 < n) (ht : n * t ≤ 0) : t ≤ 0 :=
    nonpos_of_mul_nonpos_right ht hn
  constructor
  · intro h
    by_cases hp : 0 < p
    · have hs : 0 < s := by simpa [hp] using h.symm
      have hq : 0 < q := qp c0 (by rw [eqQ]; positivity)
      have hr : 0 < r := qp c0 (by rw [eqR]; positivity)
      simp [hp, hq, hr]
    · have hs : ¬ 0 < s := by simpa [hp] using h.symm
      have nonpos {x t : ℝ} (hx : 0 < x) (ht : ¬ 0 < t) : x * t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt ht)
      have hq : ¬ 0 < q := by
        apply not_lt_of_ge (qn c0 ?_)
        rw [eqQ]
        exact add_nonpos (nonpos dc0 hp) (nonpos b0 hs)
      have hr : ¬ 0 < r := by
        apply not_lt_of_ge (qn c0 ?_)
        rw [eqR]
        exact add_nonpos (nonpos d0 hp) (nonpos cb0 hs)
      simp [hp, hq, hr]
  · intro h
    have nonpos {x t : ℝ} (hx : 0 < x) (ht : ¬ 0 < t) : x * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt ht)
    by_cases hq : 0 < q
    · have hr : ¬ 0 < r := by simpa [hq] using h
      have hp : 0 < p := by
        apply qp da0
        rw [eqP]
        exact sub_pos.mpr ((nonpos b0 hr).trans_lt (mul_pos cb0 hq))
      have hs : ¬ 0 < s := by
        apply not_lt_of_ge (qn da0 ?_)
        rw [eqS]
        exact sub_nonpos.mpr ((nonpos dc0 hr).trans (mul_pos d0 hq).le)
      simp [hp, hq, hr, hs]
    · have hr : 0 < r := by simpa [hq] using h
      have hp : ¬ 0 < p := by
        apply not_lt_of_ge (qn da0 ?_)
        rw [eqP]
        exact sub_nonpos.mpr ((nonpos cb0 hq).trans (mul_pos b0 hr).le)
      have hs : 0 < s := by
        apply qp da0
        rw [eqS]
        exact sub_pos.mpr ((nonpos d0 hq).trans_lt (mul_pos dc0 hr))
      simp [hp, hq, hr, hs]

private theorem valid_of_real (V : Fin 5 → Point) (hx : StrictMono fun i => (V i).1) :
    valid (signsOf V) := by
  intro i
  fin_cases i <;> exact valid_on_quad V hx _ _ _ _ (by decide) (by decide) (by decide)


/-- Doubled area with the indicated orientation counted as positive. -/
def directedArea (forward : Bool) (A B C : Point) : ℝ :=
  if forward then sarea A B C else -sarea A B C

/-- The two non-hull vertices are strictly inside a triangle. -/
def InteriorTriangleCase (V : Fin 5 → Point) : Prop :=
  ∃ i : Fin 3,
    let (a, b, c) := middleVertices i
    InsideTriangle (V b) (V 0) (V a) (V 4) ∧
      InsideTriangle (V c) (V 0) (V a) (V 4)

/-- There is an interior vertex whose four fan triangle signs agree
in one of the two quadrilateral hull orders. -/
def InteriorQuadrilateralCase (V : Fin 5 → Point) : Prop :=
  ∃ i : Fin 3, ∃ secondOrder forward : Bool,
    let (x, b, c) := middleVertices i
    let d := if secondOrder then (4 : Fin 5) else c
    let e := if secondOrder then c else 4
    0 < directedArea forward (V 0) (V b) (V x) ∧
      0 < directedArea forward (V b) (V d) (V x) ∧
      0 < directedArea forward (V d) (V e) (V x) ∧
      0 < directedArea forward (V e) (V 0) (V x)

/-- The three consecutive ear determinants are positive in the same orientation. -/
def OneChainCase (V : Fin 5 → Point) : Prop :=
  ∃ forward : Bool,
    0 < directedArea forward (V 0) (V 1) (V 2) ∧
    0 < directedArea forward (V 1) (V 2) (V 3) ∧
    0 < directedArea forward (V 2) (V 3) (V 4)

private theorem inside_of_directed {forward : Bool} {A B C X : Point}
    (ha : 0 < directedArea forward A B X)
    (hb : 0 < directedArea forward B C X)
    (hc : 0 < directedArea forward C A X) : InsideTriangle X A B C := by
  cases forward with
  | false =>
    refine Or.inr ⟨?_, ?_, ?_⟩
    · simpa [directedArea, sarea_swap₁₂ C A X] using hc
    · simpa [directedArea, sarea_swap₁₂ B C X] using hb
    · simpa [directedArea, sarea_swap₁₂ A B X] using ha
  | true => exact Or.inl ⟨ha, hb, hc⟩

private theorem distinct_checkedIndex (o : Fin 6) : Function.Injective (checkedIndex o) := by
  fin_cases o <;> decide

/-- The four possible classes of hull orders of five distinct,
noncollinear, horizontally sorted vertices. -/
theorem sorted_hull_cases (V : Fin 5 → Point) (hx : StrictMono fun i => (V i).1)
    (hn : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → sarea (V a) (V b) (V c) ≠ 0) :
    InteriorTriangleCase V ∨ InteriorQuadrilateralCase V ∨ OneChainCase V ∨
      ∃ o : Fin 6, IsConvexPolygon (V ∘ checkedIndex o) := by
  have hd (dir : Bool) (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (h : orientation (signsOf V) a b c = dir) : 0 < directedArea dir (V a) (V b) (V c) := by
    cases dir
    · exact neg_pos.mpr ((orientation_neg V hn a b c hab hbc hac).mp h)
    · exact (orientation_sign V hn a b c hab hbc hac).mp h
  rcases finite_catalogue _ (valid_of_real V hx) with ht | hq | hc | hsplit
  · obtain ⟨i, dir, ht⟩ := ht
    refine Or.inl ⟨i, ?_⟩
    fin_cases i <;>
      exact ⟨inside_of_directed (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.1)
          (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.2.1)
          (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.2.2.1),
        inside_of_directed (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.2.2.2.1)
          (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.2.2.2.2.1)
          (hd dir _ _ _ (by decide) (by decide) (by decide) ht.2.2.2.2.2.2)⟩
  · obtain ⟨i, secondOrder, dir, hq⟩ := hq
    refine Or.inr (Or.inl ⟨i, secondOrder, dir, ?_⟩)
    fin_cases i <;> cases secondOrder <;>
      exact ⟨hd dir _ _ _ (by decide) (by decide) (by decide) hq.1,
        hd dir _ _ _ (by decide) (by decide) (by decide) hq.2.1,
        hd dir _ _ _ (by decide) (by decide) (by decide) hq.2.2.1,
        hd dir _ _ _ (by decide) (by decide) (by decide) hq.2.2.2⟩
  · obtain ⟨dir, hc⟩ := hc
    exact Or.inr (Or.inr (Or.inl ⟨dir,
      hd dir 0 1 2 (by decide) (by decide) (by decide) hc.1,
      hd dir 1 2 3 (by decide) (by decide) (by decide) hc.2.1,
      hd dir 2 3 4 (by decide) (by decide) (by decide) hc.2.2⟩))
  · obtain ⟨o, ho⟩ := hsplit
    refine Or.inr (Or.inr (Or.inr ⟨o, ?_⟩))
    intro a b c hab hbc
    have hraw := ho (tripleIndex a b c)
    change (let (a, b, c) := triples (tripleIndex a b c)
      orientation (signsOf V) (checkedIndex o a) (checkedIndex o b) (checkedIndex o c) = true) at hraw
    rw [sorted_triple a b c hab hbc] at hraw
    have hi {p q : Fin 5} (hn : p ≠ q) := (distinct_checkedIndex o).ne hn
    exact (orientation_sign V hn _ _ _ (hi hab.ne) (hi hbc.ne) (hi (hab.trans hbc).ne)).mp hraw

end Heilbronn.Ten.Corners.U3FourSide
