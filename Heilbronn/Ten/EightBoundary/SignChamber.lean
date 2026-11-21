module

public import Heilbronn.Common.Config
public import Heilbronn.Ten.EightBoundary.Scalar

/-!
# The asymmetric eight-contact sign chamber

Sections 1–6 of `n10/hand/ASYMMETRIC_SIGN_CHAMBER.md`. Averages of the
contact coordinates are used to combine necessary area inequalities. The
two interior points remain unrestricted within the ordered chamber.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

/-- Coordinates in cyclic boundary order, followed by the two interior points
with the second obtained from the first by displacement `(u,v)`. -/
structure Chamber where
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  a₄ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  b₄ : ℝ
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

namespace Chamber

def points (T : Chamber) : Fin 10 → Point :=
  ![(0, T.a₁), (T.a₂, 0), (1 - T.b₁, 0), (1, T.b₂),
    (1, 1 - T.a₃), (1 - T.a₄, 1), (T.b₃, 1), (0, 1 - T.b₄),
    (T.x, T.y), (T.x + T.u, T.y + T.v)]

def p (T : Chamber) : ℝ := (T.b₁ + T.b₃) / 2
def q (T : Chamber) : ℝ := (T.b₂ + T.b₄) / 2
def α (T : Chamber) : ℝ := (T.a₁ + T.a₃) / 2
def β (T : Chamber) : ℝ := (T.a₂ + T.a₄) / 2

/-- The boundary contacts are ordered and both interior coordinates are nondecreasing. -/
structure Ordered (T : Chamber) : Prop where
  mem : ∀ i, T.points i ∈ unitSquare
  leftSpan : 0 < 1 - T.a₁ - T.b₄
  bottomSpan : 0 < 1 - T.a₂ - T.b₁
  rightSpan : 0 < 1 - T.a₃ - T.b₂
  topSpan : 0 < 1 - T.a₄ - T.b₃
  x_pos : 0 < T.x
  y_pos : 0 < T.y
  rightInterior : T.x + T.u < 1
  topInterior : T.y + T.v < 1
  u_nonneg : 0 ≤ T.u
  v_nonneg : 0 ≤ T.v

/-- The eight determinant sign hypotheses of the chamber. -/
structure Signs (T : Chamber) : Prop where
  ado : 0 < sarea (T.points 0) (T.points 3) (T.points 8)
  bgo : sarea (T.points 1) (T.points 6) (T.points 8) < 0
  cfp : 0 < sarea (T.points 2) (T.points 5) (T.points 9)
  ehp : 0 < sarea (T.points 4) (T.points 7) (T.points 9)
  aop : 0 < sarea (T.points 0) (T.points 8) (T.points 9)
  bop : sarea (T.points 1) (T.points 8) (T.points 9) < 0
  eop : sarea (T.points 4) (T.points 8) (T.points 9) < 0
  fop : 0 < sarea (T.points 5) (T.points 8) (T.points 9)

/-- The twelve determinant lower bounds used by the sharp chamber argument. -/
structure Clearances (T : Chamber) (s : ℝ) : Prop where
  agh : s ≤ sarea (T.points 0) (T.points 6) (T.points 7)
  bcd : s ≤ sarea (T.points 1) (T.points 2) (T.points 3)
  cde : s ≤ sarea (T.points 2) (T.points 3) (T.points 4)
  fgh : s ≤ sarea (T.points 5) (T.points 6) (T.points 7)
  ado : s ≤ sarea (T.points 0) (T.points 3) (T.points 8)
  bgo : s ≤ -sarea (T.points 1) (T.points 6) (T.points 8)
  cfp : s ≤ sarea (T.points 2) (T.points 5) (T.points 9)
  ehp : s ≤ sarea (T.points 4) (T.points 7) (T.points 9)
  aop : s ≤ sarea (T.points 0) (T.points 8) (T.points 9)
  bop : s ≤ -sarea (T.points 1) (T.points 8) (T.points 9)
  eop : s ≤ -sarea (T.points 4) (T.points 8) (T.points 9)
  fop : s ≤ sarea (T.points 5) (T.points 8) (T.points 9)

/-- The mean-product inequality and its equality case used in the cap and
reciprocal bounds. The squared difference is the arithmetic-geometric mean gap. -/
private theorem mean_product {c w₁ w₂ z₁ z₂ : ℝ}
    (hc : 0 < c) (h₁ : 0 < w₁) (h₂ : 0 < w₂)
    (e₁ : c ≤ w₁ * z₁) (e₂ : c ≤ w₂ * z₂) :
    c ≤ ((w₁ + w₂) / 2) * ((z₁ + z₂) / 2) ∧
      (c = ((w₁ + w₂) / 2) * ((z₁ + z₂) / 2) →
        w₁ = w₂ ∧ z₁ = z₂) := by
  have h₁₂ := mul_pos h₁ h₂
  have hp := mul_pos (add_pos h₁ h₂) h₂
  have hq := mul_pos (add_pos h₁ h₂) h₁
  have hm := mul_nonneg hp.le (sub_nonneg.mpr e₁)
  have hn := mul_nonneg hq.le (sub_nonneg.mpr e₂)
  have hs := mul_nonneg hc.le (sq_nonneg (w₁ - w₂))
  have hidentity :
      4 * (w₁ * w₂) * (((w₁ + w₂) / 2) * ((z₁ + z₂) / 2) - c) =
        ((w₁ + w₂) * w₂) * (w₁ * z₁ - c) +
          ((w₁ + w₂) * w₁) * (w₂ * z₂ - c) + c * (w₁ - w₂)^2 := by ring
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hh := mul_neg_of_pos_of_neg h₁₂ (sub_neg.mpr h)
    linarith only [hidentity, hm, hn, hs, hh]
  · intro e
    rw [← e, sub_self, mul_zero] at hidentity
    have hw : w₁ = w₂ := by
      by_contra hne
      have hh := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [hidentity, hm, hn, hh]
    have heq₁ : w₁ * z₁ = c := by
      by_contra hne
      have hh := mul_pos hp (sub_pos.mpr (lt_of_le_of_ne e₁ (Ne.symm hne)))
      linarith only [hidentity, hn, hs, hh]
    have heq₂ : w₂ * z₂ = c := by
      by_contra hne
      have hh := mul_pos hq (sub_pos.mpr (lt_of_le_of_ne e₂ (Ne.symm hne)))
      linarith only [hidentity, hm, hs, hh]
    exact ⟨hw, mul_left_cancel₀ h₂.ne' (by rw [← hw, heq₁, hw, heq₂])⟩

/-- The pair of oblique bounds, combined with the OP bounds at opposite contacts.
Equality forces the two distances from the associated square sides to agree. -/
private theorem reciprocal_pair {s X Y U V c₁ c₂ d₁ d₂ : ℝ}
    (hs : 0 < s) (hU : 0 < U) (hX : 0 < X) (hX' : 0 < 1 - X - U)
    (hop₁ : s ≤ X * V - Y * U + c₁ * U)
    (hop₂ : s ≤ V - U - (X * V - Y * U) + c₂ * U)
    (hob₁ : s ≤ Y - d₁ * X - c₁ * (1 - X))
    (hob₂ : s ≤ (1 - Y - V) - d₂ * (1 - X - U) - c₂ * (X + U)) :
    ((d₁ + d₂) / 2) * U + s * clearanceFactor U ≤ (U + V) / 2 ∧
      (((d₁ + d₂) / 2) * U + s * clearanceFactor U = (U + V) / 2 →
        X = 1 - X - U) := by
  have hU1 : 0 < 1 - U := by linarith
  let r := X * V - Y * U
  have h₁ : s * (1 + U) ≤ X * (V - r - U * d₁ + s) := by
    dsimp [r]
    nlinarith only [mul_le_mul_of_nonneg_right hop₁ (show 0 ≤ 1 - X by linarith),
      mul_le_mul_of_nonneg_right hob₁ hU.le]
  have h₂ : s * (1 + U) ≤ (1 - X - U) * (U + r - U * d₂ + s) := by
    dsimp [r]
    nlinarith only [mul_le_mul_of_nonneg_right hop₂ (show 0 ≤ X + U by positivity),
      mul_le_mul_of_nonneg_right hob₂ hU.le]
  obtain ⟨hav, heav⟩ := mean_product (mul_pos hs (by positivity)) hX hX' h₁ h₂
  have hav' :
      ((X + (1 - X - U)) / 2) *
          ((V - r - U * d₁ + s + (U + r - U * d₂ + s)) / 2) =
        (1 - U) / 2 * ((U + V) / 2 - (d₁ + d₂) / 2 * U + s) := by ring
  rw [hav'] at hav heav
  have he : s * clearanceFactor U = s * (1 + 3 * U) / (1 - U) := by
    unfold clearanceFactor
    ring
  rw [add_comm, he, ← le_sub_iff_add_le, div_le_iff₀ hU1]
  refine ⟨by nlinarith only [hav], ?_⟩
  intro e
  have e' := congrArg (fun t : ℝ => t * (1 - U)) e
  rw [add_mul, div_mul_cancel₀ _ hU1.ne'] at e'
  exact (heav (by nlinarith only [e'])).1

/-- The twelve triangles give these bounds on the four mean contact offsets,
with equality information from the two mean-product arguments. -/
private structure Bounds (T : Chamber) (s : ℝ) : Prop where
  p_pos : 0 < T.p
  q_pos : 0 < T.q
  cap₁ : s ≤ T.p * (1 - T.α - T.q)
  cap₂ : s ≤ T.q * (1 - T.β - T.p)
  op₁ : 2 * s + T.u - T.v ≤ 2 * T.α * T.u
  op₂ : 2 * s + T.v - T.u ≤ 2 * T.β * T.v
  oblique₁ : 0 < T.u → T.q * T.u + s * clearanceFactor T.u ≤ (T.u + T.v) / 2
  oblique₂ : 0 < T.v → T.p * T.v + s * clearanceFactor T.v ≤ (T.u + T.v) / 2
  oblique₁_eq : 0 < T.u → T.q * T.u + s * clearanceFactor T.u = (T.u + T.v) / 2 →
    T.x = 1 - T.x - T.u
  oblique₂_eq : 0 < T.v → T.p * T.v + s * clearanceFactor T.v = (T.u + T.v) / 2 →
    T.y = 1 - T.y - T.v
  cap₁_eq : s = T.p * (1 - T.α - T.q) →
    T.b₁ = T.b₃ ∧ 1 - T.a₃ - T.b₂ = 1 - T.a₁ - T.b₄
  cap₂_eq : s = T.q * (1 - T.β - T.p) →
    T.b₂ = T.b₄ ∧ 1 - T.a₂ - T.b₁ = 1 - T.a₄ - T.b₃

/-- The active determinant bounds follow from the usual minimum-area hypothesis. -/
theorem clearances_of_min (T : Chamber) (hT : T.Ordered) (hsgn : T.Signs)
    {s : ℝ} (hs : 0 < s) (hmin : s / 2 ≤ minTriangleArea T.points) :
    Clearances T s := by
  have hpos (i j k : Fin 10) (h : 0 ≤ sarea (T.points i) (T.points j) (T.points k))
      (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      s ≤ sarea (T.points i) (T.points j) (T.points k) := by
    have hh := two_mul_le_sarea_of_nonneg (by positivity : 0 < s / 2) h
      (area_of_le_min hmin i j k hij hjk hik)
    linarith only [hh]
  have hneg (i j k : Fin 10) (h : sarea (T.points i) (T.points j) (T.points k) ≤ 0)
      (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      s ≤ -sarea (T.points i) (T.points j) (T.points k) := by
    have hh := sarea_le_of_nonpos (by positivity : 0 < s / 2) h
      (area_of_le_min hmin i j k hij hjk hik)
    linarith only [hh]
  have h₁ : 0 ≤ T.b₃ := (hT.mem 6).1
  have h₂ : 0 ≤ T.b₂ := (hT.mem 3).2.2.1
  have h₃ : 0 ≤ T.b₁ := by
    have hh : 1-T.b₁ ≤ 1 := (hT.mem 2).2.1
    linarith only [hh]
  have h₄ : 0 ≤ T.b₄ := by
    have hh : 1-T.b₄ ≤ 1 := (hT.mem 7).2.2.2
    linarith only [hh]
  constructor
  · apply hpos 0 6 7 (by
      simp [points,sarea]
      nlinarith only [mul_nonneg h₁ hT.leftSpan.le]) <;> decide
  · apply hpos 1 2 3 (by
      simp [points,sarea]
      nlinarith only [mul_nonneg h₂ hT.bottomSpan.le]) <;> decide
  · apply hpos 2 3 4 (by
      simp [points,sarea]
      nlinarith only [mul_nonneg h₃ hT.rightSpan.le]) <;> decide
  · apply hpos 5 6 7 (by
      simp [points,sarea]
      nlinarith only [mul_nonneg h₄ hT.topSpan.le]) <;> decide
  · exact hpos 0 3 8 hsgn.ado.le (by decide) (by decide) (by decide)
  · exact hneg 1 6 8 hsgn.bgo.le (by decide) (by decide) (by decide)
  · exact hpos 2 5 9 hsgn.cfp.le (by decide) (by decide) (by decide)
  · exact hpos 4 7 9 hsgn.ehp.le (by decide) (by decide) (by decide)
  · exact hpos 0 8 9 hsgn.aop.le (by decide) (by decide) (by decide)
  · exact hneg 1 8 9 hsgn.bop.le (by decide) (by decide) (by decide)
  · exact hneg 4 8 9 hsgn.eop.le (by decide) (by decide) (by decide)
  · exact hpos 5 8 9 hsgn.fop.le (by decide) (by decide) (by decide)

/-- The required determinant bounds, expressed in the eight boundary coordinates and
the two interior points. The signs of the four corner triangles follow from the spans. -/
private theorem geometric_bounds_of_clearance (T : Chamber) (hT : T.Ordered)
    {s : ℝ} (hs : 0 < s) (hc : Clearances T s) :
    Bounds T s := by
  let r := T.x * T.v - T.y * T.u
  have hab : s ≤ r + T.a₁ * T.u := by
    have hh := hc.aop
    change s ≤ sarea (0, T.a₁) (T.x, T.y) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea, r] at *
    linarith only [hh]
  have hbb : s ≤ T.a₂ * T.v - r := by
    have hh := hc.bop
    change s ≤ -sarea (T.a₂, 0) (T.x, T.y) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea, r] at *
    linarith only [hh]
  have heb : s ≤ T.v - T.u + T.a₃ * T.u - r := by
    have hh := hc.eop
    change s ≤ -sarea (1, 1 - T.a₃) (T.x, T.y) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea, r] at *
    linarith only [hh]
  have hfb : s ≤ T.u - T.v + T.a₄ * T.v + r := by
    have hh := hc.fop
    change s ≤ sarea (1 - T.a₄, 1) (T.x, T.y) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea, r] at *
    linarith only [hh]
  have hado : s ≤ T.y - T.b₂ * T.x - T.a₁ * (1 - T.x) := by
    have hh := hc.ado
    change s ≤ sarea (0, T.a₁) (1, T.b₂) (T.x, T.y) at hh
    dsimp [sarea] at hh
    linarith only [hh]
  have hehp : s ≤ (1 - T.y - T.v) - T.b₄ * (1 - T.x - T.u) -
      T.a₃ * (T.x + T.u) := by
    have hh := hc.ehp
    change s ≤ sarea (1, 1 - T.a₃) (0, 1 - T.b₄) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea] at hh
    linarith only [hh]
  have hbgo : s ≤ T.x - T.b₃ * T.y - T.a₂ * (1 - T.y) := by
    have hh := hc.bgo
    change s ≤ -sarea (T.a₂, 0) (T.b₃, 1) (T.x, T.y) at hh
    dsimp [sarea] at hh
    linarith only [hh]
  have hcfp : s ≤ (1 - T.x - T.u) - T.b₁ * (1 - T.y - T.v) -
      T.a₄ * (T.y + T.v) := by
    have hh := hc.cfp
    change s ≤ sarea (1 - T.b₁, 0) (1 - T.a₄, 1) (T.x + T.u, T.y + T.v) at hh
    dsimp [sarea] at hh
    linarith only [hh]
  have hc₁ : s ≤ T.b₃ * (1 - T.a₁ - T.b₄) := by
    have e : sarea (T.points 0) (T.points 6) (T.points 7) =
        T.b₃ * (1 - T.a₁ - T.b₄) := by
      change sarea (0, T.a₁) (T.b₃, 1) (0, 1 - T.b₄) = _
      dsimp [sarea]
      ring
    simpa only [e] using hc.agh
  have hc₂ : s ≤ T.b₂ * (1 - T.a₂ - T.b₁) := by
    have e : sarea (T.points 1) (T.points 2) (T.points 3) =
        T.b₂ * (1 - T.a₂ - T.b₁) := by
      change sarea (T.a₂, 0) (1 - T.b₁, 0) (1, T.b₂) = _
      dsimp [sarea]
      ring
    simpa only [e] using hc.bcd
  have hc₃ : s ≤ T.b₁ * (1 - T.a₃ - T.b₂) := by
    have e : sarea (T.points 2) (T.points 3) (T.points 4) =
        T.b₁ * (1 - T.a₃ - T.b₂) := by
      change sarea (1 - T.b₁, 0) (1, T.b₂) (1, 1 - T.a₃) = _
      dsimp [sarea]
      ring
    simpa only [e] using hc.cde
  have hc₄ : s ≤ T.b₄ * (1 - T.a₄ - T.b₃) := by
    have e : sarea (T.points 5) (T.points 6) (T.points 7) =
        T.b₄ * (1 - T.a₄ - T.b₃) := by
      change sarea (1 - T.a₄, 1) (T.b₃, 1) (0, 1 - T.b₄) = _
      dsimp [sarea]
      ring
    simpa only [e] using hc.fgh
  obtain ⟨hcap₁, hcap₁_eq⟩ := mean_product hs hT.rightSpan hT.leftSpan
    (show s ≤ _ * _ by rwa [mul_comm] at hc₃)
    (show s ≤ _ * _ by rwa [mul_comm] at hc₁)
  obtain ⟨hcap₂, hcap₂_eq⟩ := mean_product hs hT.bottomSpan hT.topSpan
    (show s ≤ _ * _ by rwa [mul_comm] at hc₂)
    (show s ≤ _ * _ by rwa [mul_comm] at hc₄)
  have hq (hu : 0 < T.u) := reciprocal_pair hs hu hT.x_pos
    (show 0 < 1 - T.x - T.u by linarith [hT.rightInterior]) hab
    (show s ≤ T.v - T.u - r + T.a₃ * T.u by linarith only [heb]) hado hehp
  have hp (hv : 0 < T.v) := reciprocal_pair hs hv hT.y_pos
    (show 0 < 1 - T.y - T.v by linarith [hT.topInterior])
    (show s ≤ T.y * T.u - T.x * T.v + T.a₂ * T.v by
      dsimp [r] at hbb
      linarith only [hbb])
    (show s ≤ T.u - T.v - (T.y * T.u - T.x * T.v) + T.a₄ * T.v by
      dsimp [r] at hfb
      linarith only [hfb])
    hbgo hcfp
  have hpositive {b span : ℝ} (hp : 0 < span) (hc : s ≤ b * span) : 0 < b :=
    pos_of_mul_pos_left (hs.trans_le hc) hp.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hu => (hq hu).1, ?_, fun hu => (hq hu).2, ?_, ?_, ?_⟩
  · unfold p
    linarith only [hpositive hT.leftSpan hc₁, hpositive hT.rightSpan hc₃]
  · unfold q
    linarith only [hpositive hT.bottomSpan hc₂, hpositive hT.topSpan hc₄]
  · unfold p α q
    linarith only [hcap₁]
  · unfold p β q
    linarith only [hcap₂]
  · unfold α
    linarith only [hab, heb]
  · unfold β
    linarith only [hbb, hfb]
  · intro hv
    unfold p
    simpa only [add_comm] using (hp hv).1
  · intro hv
    unfold p
    simpa only [add_comm] using (hp hv).2

  · intro hh
    obtain ⟨e₁, e₂⟩ := hcap₁_eq (by unfold p α q at hh; linarith only [hh])
    exact ⟨e₂, e₁⟩
  · intro hh
    obtain ⟨e₁, e₂⟩ := hcap₂_eq (by unfold p β q at hh; linarith only [hh])
    exact ⟨e₂, e₁⟩

private theorem geometric_bounds (T : Chamber) (hT : T.Ordered) (hsgn : T.Signs)
    {s : ℝ} (hs : 0 < s) (hmin : s / 2 ≤ minTriangleArea T.points) : Bounds T s :=
  geometric_bounds_of_clearance T hT hs (clearances_of_min T hT hsgn hs hmin)

private theorem two_Astar_eq_a_mul : 2 * Astar = a * (1 - 2 * g) := by
  unfold Astar a
  have h := g_root
  unfold f at h
  linear_combination 1 / 4 * h

/-- The chamber bound and its equality case, with both displacements positive. -/
theorem bound_of_clearances (T : Chamber) (hT : T.Ordered)
    (hu : 0 < T.u) (hv : 0 < T.v) {s : ℝ} (hs : 0 < s) (hc : Clearances T s) :
    s ≤ 2 * Astar ∧ (s = 2 * Astar → T.points = optimalConfiguration) := by
  have B := geometric_bounds_of_clearance T hT hs hc
  let u := T.u
  let v := T.v
  let p := T.p
  let q := T.q
  let D := (u + v) / 2
  let k := min (p / u) (q / v)
  let M := max u v
  let m := min u v
  have hp : 0 < p := B.p_pos
  have hq : 0 < q := B.q_pos
  have hk : 0 < k := lt_min (div_pos hp hu) (div_pos hq hv)
  have hku : k * u ≤ p := (le_div_iff₀ hu).1 (min_le_left ..)
  have hkv : k * v ≤ q := (le_div_iff₀ hv).1 (min_le_right ..)
  have hku₀ := mul_pos hk hu
  have hkv₀ := mul_pos hk hv
  have hm : 0 < m := lt_min hu hv
  have hM : 0 < M := hu.trans_le (le_max_left ..)
  have hM₁ : M < 1 := max_lt (by linarith [hT.rightInterior, hT.x_pos])
    (by linarith [hT.topInterior, hT.y_pos])
  have hmM : m ≤ M := (min_le_left ..).trans (le_max_left ..)
  have hMm : M * m = u * v := by
    rcases le_total u v with h | h
    · simp [M, m, max_eq_right h, min_eq_left h, mul_comm]
    · simp [M, m, max_eq_left h, min_eq_right h]
  have hsum : (M + m) / 2 = D := by
    rcases le_total u v with h | h
    · simp [M, m, D, max_eq_right h, min_eq_left h, add_comm]
    · simp [M, m, D, max_eq_left h, min_eq_right h]
  have hcap₁ : s * u ≤ p * (D - s - q * u) := by
    have h₁ := mul_le_mul_of_nonneg_right B.cap₁ hu.le
    have h₂ := mul_le_mul_of_nonneg_right B.op₁ hp.le
    dsimp [u, v, p, q, D] at *
    linarith only [h₁, h₂]
  have hcap₂ : s * v ≤ q * (D - s - p * v) := by
    have h₁ := mul_le_mul_of_nonneg_right B.cap₂ hv.le
    have h₂ := mul_le_mul_of_nonneg_right B.op₂ hq.le
    dsimp [u, v, p, q, D] at *
    linarith only [h₁, h₂]
  have hcap : s + p * q ≤ k * (D - s) := by
    have hj₁ : s + p * q ≤ (p / u) * (D - s) := by
      have hh : (s + p * q) * u ≤ p * (D - s) := by linarith only [hcap₁]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hu).2 hh
    have hj₂ : s + p * q ≤ (q / v) * (D - s) := by
      have hh : (s + p * q) * v ≤ q * (D - s) := by linarith only [hcap₂]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hv).2 hh
    rcases le_total (p / u) (q / v) with h | h
    · simpa only [k, min_eq_left h] using hj₁
    · simpa only [k, min_eq_right h] using hj₂
  have hkprod : k * (k * M * m) ≤ p * q := by
    have hh := mul_le_mul hku hkv hkv₀.le hp.le
    rw [mul_assoc k M m, hMm]
    linarith only [hh]
  have hfirst : s * (1 + k) ≤ k * ((M + m) / 2 - k * M * m) := by
    rw [hsum]
    linarith only [hcap, hkprod]
  have hsecond : s * clearanceFactor M ≤ (M + m) / 2 - k * M * m := by
    rw [hsum, mul_assoc k M m, hMm]
    rcases le_total u v with h | h
    · rw [show M = v from max_eq_right h]
      have hh := mul_le_mul_of_nonneg_right hku hv.le
      dsimp only [u, v, p, D] at hh ⊢
      linarith only [B.oblique₂ hv, hh]
    · rw [show M = u from max_eq_left h]
      have hh := mul_le_mul_of_nonneg_right hkv hu.le
      dsimp only [u, v, q, D] at hh ⊢
      linarith only [B.oblique₁ hu, hh]
  by_cases hsmall : M ≤ 1 / 10
  · have hlt := small_displacement hm hmM hsmall hk hsecond
    have hlt' : s < 2 * Astar := by linarith [threshold_lt_Astar]
    exact ⟨hlt'.le, fun h => (hlt'.ne h).elim⟩
  obtain ⟨hle, hke⟩ := le_envelope hm hmM (le_of_not_ge hsmall) hM₁ hk hfirst hsecond
  obtain ⟨hed, hme⟩ := envelope_le_diagonal hM hM₁ hmM
  obtain ⟨hdiag, hge⟩ := diagonalEnvelope_le_root
    (show (1 - M) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨by linarith, by linarith⟩)
  refine ⟨hle.trans (hed.trans hdiag), ?_⟩
  intro he
  have hle' : s = envelope M m := le_antisymm hle (he ▸ hed.trans hdiag)
  have hme' : m = M := hme (le_antisymm hed (hle' ▸ he ▸ hdiag))
  have hge' : (1 - M) / 2 = g :=
    hge (le_antisymm hdiag (he ▸ hle.trans hed))
  have hke' := hke hle'
  have hM_eq : M = 1 - 2 * g := by linarith only [hge']
  have hMu : M = u := le_antisymm (hme' ▸ min_le_left ..) (le_max_left ..)
  have hMv : M = v := le_antisymm (hme' ▸ min_le_right ..) (le_max_right ..)
  have hD : D = M := by dsimp [D]; rw [← hMu, ← hMv]; ring
  have hkM : k * M = g / 2 := by
    rw [hke']
    field_simp [hM.ne']
    linarith only [hge']
  have hratio : 1 + k = k * clearanceFactor M := by
    have hden : 1 - M ≠ 0 := by linarith
    rw [hke']
    unfold clearanceFactor
    field_simp [hden, hM.ne']
    ring
  have hsat₂ : s * clearanceFactor M = (M + m) / 2 - k * M * m := by
    rw [hle', hke']
    have hden : 1 - M ≠ 0 := by linarith
    unfold envelope clearanceFactor
    field_simp [hden, hM.ne']
    ring
  have hsat₁ : s + k * (k * M * m) = k * (D - s) := by
    rw [hsum] at hsat₂
    have hh := congrArg (k * ·) hsat₂
    have hh' := congrArg (s * ·) hratio
    linarith only [hh, hh']
  have hprod : p * q = (k * u) * (k * v) := by
    have hh : k * (k * M * m) = (k * u) * (k * v) := by
      rw [mul_assoc k M m, hMm]
      ring
    linarith only [hcap, hsat₁, hkprod, hh]
  have hpe : p = k * u := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right (lt_of_le_of_ne hku (Ne.symm hne)) hkv₀
    have hh := mul_le_mul_of_nonneg_left hkv hp.le
    linarith only [hlt, hh, hprod]
  have hqe : q = k * v := by
    rw [hpe] at hprod
    exact mul_left_cancel₀ hku₀.ne' hprod
  have hcap_eq₁ : s = p * (1 - T.α - q) := by
    have h₁ : u * (s + p * q) = p * (D - s) := by
      rw [hprod]
      have hh : (k * u) * (k * v) = k * (k * M * m) := by
        rw [mul_assoc k M m, hMm]
        ring
      rw [hh, hsat₁, hpe]
      ring
    have h₂ := mul_le_mul_of_nonneg_right B.op₁ hp.le
    have h₃ : s ≤ p * (1 - T.α - q) := B.cap₁
    apply le_antisymm h₃
    apply le_of_mul_le_mul_right _ hu
    dsimp [p, q, u, D] at *
    linarith only [h₁, h₂]
  have hcap_eq₂ : s = q * (1 - T.β - p) := by
    have h₁ : v * (s + p * q) = q * (D - s) := by
      rw [hprod]
      have hh : (k * u) * (k * v) = k * (k * M * m) := by
        rw [mul_assoc k M m, hMm]
        ring
      rw [hh, hsat₁, hqe]
      ring
    have h₂ := mul_le_mul_of_nonneg_right B.op₂ hq.le
    have h₃ : s ≤ q * (1 - T.β - p) := B.cap₂
    apply le_antisymm h₃
    apply le_of_mul_le_mul_right _ hv
    dsimp [p, q, v, D] at *
    linarith only [h₁, h₂]
  have hx := B.oblique₁_eq hu (by
    change q * u + s * clearanceFactor u = D
    rw [hqe, ← hMu, ← hMv]
    rw [hsum, hme'] at hsat₂
    linarith only [hsat₂])
  have hy := B.oblique₂_eq hv (by
    change p * v + s * clearanceFactor v = D
    rw [hpe, ← hMu, ← hMv]
    rw [hsum, hme'] at hsat₂
    linarith only [hsat₂])
  obtain ⟨hb₁, ha₁⟩ := B.cap₁_eq hcap_eq₁
  obtain ⟨hb₂, ha₂⟩ := B.cap₂_eq hcap_eq₂
  have hpeq : T.p = g / 2 := by change p = _; rw [hpe, ← hMu, hkM]
  have hqeq : T.q = g / 2 := by change q = _; rw [hqe, ← hMv, hkM]
  have hα : T.α = a := by
    have hh : s = T.α * M := by
      have haux : s + k * (k * M * m) = k * (M - s) := by rwa [hD] at hsat₁
      have hsimp : k * (k * M * m) = p * q := by
        rw [hprod, mul_assoc k M m, hMm]
        ring
      rw [hsimp] at haux
      have hcleared := congrArg (M * ·) haux
      rw [show M * (k * (M - s)) = p * (M - s) by rw [hpe, ← hMu]; ring] at hcleared
      have heq : p * (s - T.α * M) = 0 := by
        have hcleared' := congrArg (M * ·) hcap_eq₁
        linarith only [hcleared, hcleared']
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hp.ne')
    rw [he, two_Astar_eq_a_mul, ← hM_eq] at hh
    exact mul_right_cancel₀ hM.ne' hh.symm
  have hβ : T.β = a := by
    have hh : s = T.β * M := by
      have haux : s + k * (k * M * m) = k * (M - s) := by rwa [hD] at hsat₁
      have hsimp : k * (k * M * m) = p * q := by
        rw [hprod, mul_assoc k M m, hMm]
        ring
      rw [hsimp] at haux
      have hcleared := congrArg (M * ·) haux
      rw [show M * (k * (M - s)) = q * (M - s) by rw [hqe, ← hMv]; ring] at hcleared
      have heq : q * (s - T.β * M) = 0 := by
        have hcleared' := congrArg (M * ·) hcap_eq₂
        linarith only [hcleared, hcleared']
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hq.ne')
    rw [he, two_Astar_eq_a_mul, ← hM_eq] at hh
    exact mul_right_cancel₀ hM.ne' hh.symm
  have hu_eq : T.u = 1 - 2 * g := hMu.symm.trans hM_eq
  have hv_eq : T.v = 1 - 2 * g := hMv.symm.trans hM_eq
  have hx_eq : T.x = g := by linarith only [hx, hu_eq]
  have hy_eq : T.y = g := by linarith only [hy, hv_eq]
  have hT_eq : T = ⟨a, a, a, a, g/2, g/2, g/2, g/2, g, g, 1-2*g, 1-2*g⟩ := by
    unfold α at hα
    unfold β at hβ
    unfold Chamber.p at hpeq
    unfold Chamber.q at hqeq
    cases T
    congr <;> linarith only [hα, hβ, hpeq, hqeq, hb₁, hb₂, ha₁, ha₂,
      hu_eq, hv_eq, hx_eq, hy_eq]
  rw [hT_eq]
  funext i
  fin_cases i <;> (simp [points, optimalConfiguration]; try ring)

/-- The chamber bound and equality case for the minimum of all triangle areas. -/
theorem bound_of_pos (T : Chamber) (hT : T.Ordered) (hsgn : T.Signs)
    (hu : 0 < T.u) (hv : 0 < T.v) {s : ℝ} (hs : 0 < s) (hmin : s / 2 ≤ minTriangleArea T.points) :
    s ≤ 2 * Astar ∧ (s = 2 * Astar → T.points = optimalConfiguration) :=
  bound_of_clearances T hT hu hv hs (clearances_of_min T hT hsgn hs hmin)

/-- On a closed displacement face, the surviving oblique bound alone gives
strictly smaller clearance. This is the zero-displacement specialization of
the bound in Section 4. -/
private theorem closed_face_clearance {z c s : ℝ} (hz : 0 < z) (hz' : z < 1) (hc : 0 ≤ c)
    (h : c * z + s * clearanceFactor z ≤ z / 2) :
    s ≤ 1 / 18 := by
  have hden : 0 < 1 - z := by linarith
  have hden' : 0 < 1 + 3 * z := by linarith
  have h₁ : s * (1 + 3 * z) / (1 - z) ≤ z / 2 := by
    have hprod := mul_nonneg hc hz.le
    have he : s * clearanceFactor z = s * (1 + 3 * z) / (1 - z) := by
      unfold clearanceFactor
      ring
    rw [he] at h
    linarith only [h, hprod]
  have h₂ := (div_le_iff₀ hden).1 h₁
  apply le_of_mul_le_mul_right _ hden'
  nlinarith only [h₂, sq_nonneg (3 * z - 1)]

/-- The sharp bound and equality classification in the asymmetric sign chamber,
including the closed displacement faces. -/
theorem minTriangleArea_le (T : Chamber) (hT : T.Ordered) (hsgn : T.Signs) :
    minTriangleArea T.points ≤ Astar ∧
      (minTriangleArea T.points = Astar → T.points = optimalConfiguration) := by
  let s := 2 * minTriangleArea T.points
  have hmin : s / 2 ≤ minTriangleArea T.points := by dsimp [s]; linarith only
  by_cases hs : 0 < s
  · obtain hu | hu := hT.u_nonneg.eq_or_lt
    · obtain hv | hv := hT.v_nonneg.eq_or_lt
      · have e : T.points 8 = T.points 9 := by
          change (T.x, T.y) = (T.x + T.u, T.y + T.v)
          simp [← hu, ← hv]
        have h := hsgn.aop
        rw [← e, sarea_self₂₃] at h
        exact (lt_irrefl _ h).elim
      · have B := geometric_bounds T hT hsgn hs hmin
        have hv₁ : T.v < 1 := by linarith [hT.y_pos, hT.topInterior]
        have hb := closed_face_clearance hv hv₁ B.p_pos.le (by
          simpa only [← hu, zero_add] using B.oblique₂ hv)
        have hlt : minTriangleArea T.points < Astar := by
          dsimp [s] at hb
          linarith [threshold_lt_Astar]
        exact ⟨hlt.le, fun hh => (hlt.ne hh).elim⟩
    · obtain hv | hv := hT.v_nonneg.eq_or_lt
      · have B := geometric_bounds T hT hsgn hs hmin
        have hu₁ : T.u < 1 := by linarith [hT.x_pos, hT.rightInterior]
        have hb := closed_face_clearance hu hu₁ B.q_pos.le (by
          simpa only [← hv, add_zero] using B.oblique₁ hu)
        have hlt : minTriangleArea T.points < Astar := by
          dsimp [s] at hb
          linarith [threshold_lt_Astar]
        exact ⟨hlt.le, fun hh => (hlt.ne hh).elim⟩
      · obtain ⟨h₁, h₂⟩ := bound_of_pos T hT hsgn hu hv hs hmin
        dsimp [s] at h₁ h₂
        exact ⟨by linarith only [h₁], fun hh => h₂ (by rw [hh])⟩
  · have hlt : minTriangleArea T.points < Astar := by
      dsimp [s] at hs
      linarith [Astar_pos]
    exact ⟨hlt.le, fun hh => (hlt.ne hh).elim⟩

end Chamber
end Heilbronn.Ten.EightBoundary
