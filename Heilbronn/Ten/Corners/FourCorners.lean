module

public import Heilbronn.Ten.Construction.Parameters
public import Heilbronn.Nine.Corners.FourCorners

/-!
# Ten points with all four square corners

Following `n10/hand/FOUR_CORNERS.md`, the six remaining points enter four rotated
triangular regions. Each region holds at most two. The line through a pair crosses the
opposite side in a central interval, so the inner members of two pairs yield the quadratic
bound on the minimum area. The regions and rotations are shared with the nine-point proof.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.FourCorners

open Heilbronn.Nine.FourCorners

/-- The bound on doubled minimum area for four occupied corners. -/
def sigma : ℝ := (Real.sqrt 33 - 5) / 8

private theorem sigma_poly : 8 * sigma ^ 2 + 10 * sigma - 1 = 0 := by
  unfold sigma
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]

private theorem sigma_gt : 9 / 100 < sigma := by
  unfold sigma
  have h : (143 / 25 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private theorem sigma_lt : sigma < 1 / 10 := by
  unfold sigma
  have h : Real.sqrt (33 : ℝ) < 29 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The four-corner bound is strictly below the candidate area. -/
theorem sigma_half_lt_Astar : sigma / 2 < Astar := by
  let c : ℝ := 93073 / 1000000
  have hc : c < 2 * Astar := fine_threshold_lt_two_Astar
  have hsig : sigma < c := by
    by_contra! h
    have hh : 0 ≤ (sigma - c) * (8 * (sigma + c) + 10) := by
      apply mul_nonneg (sub_nonneg.mpr h)
      linarith [sigma_gt, show 0 < c by norm_num [c]]
    have hpos : 0 < 8 * c ^ 2 + 10 * c - 1 := by norm_num [c]
    nlinarith only [hh, hpos, sigma_poly]
  linarith

private def corner (i : Fin 4) : Point := ![(0, 0), (0, 1), (1, 1), (1, 0)] i

private theorem corner_injective : Function.Injective corner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [corner] at h

private theorem rotK_corner (r i : Fin 4) : rotK r (corner (r + i)) = corner i := by
  fin_cases r <;> fin_cases i <;> norm_num [rotK, corner, Fin.add_def]

private theorem region_of_clearance {s : ℝ} (P : Point) (hP : P ∈ unitSquare)
    (h : ∀ i j : Fin 4, i ≠ j → s ≤ |sarea (corner i) (corner j) P|) :
    ∃ k : Fin 4, P ∈ fcRegion k s := by
  obtain ⟨x0, x1, y0, y1⟩ := hP
  have a1 := h 0 1 (by decide)
  have a2 := h 2 3 (by decide)
  have a3 := h 0 3 (by decide)
  have a4 := h 1 2 (by decide)
  have a5 := h 0 2 (by decide)
  have a6 := h 1 3 (by decide)
  have e1 : sarea (corner 0) (corner 1) P = -P.1 := by norm_num [corner, sarea]
  have e2 : sarea (corner 2) (corner 3) P = P.1 - 1 := by norm_num [corner, sarea]
  have e3 : sarea (corner 0) (corner 3) P = P.2 := by norm_num [corner, sarea]
  have e4 : sarea (corner 1) (corner 2) P = P.2 - 1 := by norm_num [corner, sarea]
  have e5 : sarea (corner 0) (corner 2) P = -(P.1 - P.2) := by norm_num [corner, sarea]
  have e6 : sarea (corner 1) (corner 3) P = P.1 + P.2 - 1 := by norm_num [corner, sarea]; ring
  rw [e1, abs_neg, abs_of_nonneg x0] at a1
  rw [e2, abs_of_nonpos (by linarith)] at a2
  rw [e3, abs_of_nonneg y0] at a3
  rw [e4, abs_of_nonpos (by linarith)] at a4
  rw [e5, abs_neg] at a5
  rw [e6] at a6
  rcases le_abs'.1 a5 with h5 | h5 <;> rcases le_abs'.1 a6 with h6 | h6
  · exact ⟨0, ⟨a1, by linarith, by linarith⟩⟩
  · exact ⟨1, ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨3, ⟨a3, by linarith, by linarith⟩⟩
  · exact ⟨2, ⟨by linarith, by linarith, by linarith⟩⟩

private theorem left_sarea_upper {s : ℝ} (hs : 9 / 100 ≤ s) (hs' : s ≤ 1 / 10)
    {P Q : Point} (hP : P ∈ leftRegion s) (hQ : Q ∈ leftRegion s) (hpq : P.1 ≤ Q.1) :
    sarea (0, 0) P Q < s := by
  obtain ⟨p1, p2, p3⟩ := hP
  obtain ⟨q1, q2, q3⟩ := hQ
  have hp0 : 0 ≤ P.1 := by linarith
  have hq0 : 0 ≤ Q.1 := by linarith
  have hcoef : 0 ≤ 1 - s - 2 * Q.1 := by linarith
  have hsq : (1 - 2 * s) ^ 2 ≤ (41 / 50 : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2 * s - 9 / 50 by linarith)
      (show 0 ≤ 91 / 50 - 2 * s by linarith)]
  calc
    sarea (0, 0) P Q = P.1 * Q.2 - Q.1 * P.2 := by simp [sarea]; ring
    _ ≤ P.1 * (1 - s - Q.1) - Q.1 * (P.1 + s) := by
      linarith only [mul_le_mul_of_nonneg_left (show Q.2 ≤ 1 - s - Q.1 by linarith) hp0,
        mul_le_mul_of_nonneg_left p2 hq0]
    _ ≤ Q.1 * (1 - 2 * s - 2 * Q.1) := by
      nlinarith only [mul_le_mul_of_nonneg_right hpq hcoef]
    _ ≤ (1 - 2 * s) ^ 2 / 8 := by nlinarith only [sq_nonneg (Q.1 - (1 - 2 * s) / 4)]
    _ < s := by linarith

private theorem pair_span {s : ℝ} (hs : 9 / 100 ≤ s) (hs' : s ≤ 1 / 10)
    {P Q : Point} (hP : P ∈ leftRegion s) (hQ : Q ∈ leftRegion s) (hpq : P.1 ≤ Q.1)
    (hA : s ≤ |sarea (0, 0) P Q|) (hB : s ≤ |sarea (0, 1) P Q|) :
    sarea (0, 0) P Q ≤ -s ∧ s ≤ sarea (0, 1) P Q ∧ 2 * s ≤ Q.1 - P.1 := by
  have href {X : Point} (hX : X ∈ leftRegion s) : (X.1, 1 - X.2) ∈ leftRegion s := by
    obtain ⟨h₁, h₂, h₃⟩ := hX
    exact ⟨h₁, by linarith, by linarith⟩
  have h1 := left_sarea_upper hs hs' hP hQ hpq
  have h2 := left_sarea_upper hs hs' (href hP) (href hQ) hpq
  have he : sarea (0, 0) (P.1, 1 - P.2) (Q.1, 1 - Q.2) = -sarea (0, 1) P Q := by
    simp [sarea]; ring
  rw [he] at h2
  have hleft : sarea (0, 0) P Q ≤ -s := by rcases le_abs'.1 hA with h | h <;> linarith
  have htop : s ≤ sarea (0, 1) P Q := by rcases le_abs'.1 hB with h | h <;> linarith
  have hdiff : sarea (0, 1) P Q = sarea (0, 0) P Q + (Q.1 - P.1) := by
    simp [sarea]; ring
  exact ⟨hleft, htop, by linarith⟩

private theorem no_three_left {s : ℝ} (hs : 9 / 100 ≤ s)
    {P Q R : Point} (hP : P ∈ leftRegion s) (hQ : Q ∈ leftRegion s)
    (hR : R ∈ leftRegion s) (ePQ : 2 * s ≤ |Q.1 - P.1|)
    (ePR : 2 * s ≤ |R.1 - P.1|) (eQR : 2 * s ≤ |R.1 - Q.1|) : False := by
  obtain ⟨p₁, p₂, p₃⟩ := hP
  obtain ⟨q₁, q₂, q₃⟩ := hQ
  obtain ⟨r₁, r₂, r₃⟩ := hR
  rcases le_abs'.1 ePQ with l | l <;> rcases le_abs'.1 ePR with m | m <;>
    rcases le_abs'.1 eQR with n | n <;> linarith

private theorem sarea_pairLine {P Q : Point} (hd : Q.1 - P.1 ≠ 0) (Z : Point) :
    sarea Z P Q = (Q.1 - P.1) * (Z.2 - pairLine P Q Z.1) := by
  rw [← sarea_cycle Z P Q]
  exact Heilbronn.Nine.FourCorners.sarea_pairLine
    (Ne.symm (sub_ne_zero.mp hd)) Z

private theorem pairLine_affine (P Q : Point) (x : ℝ) :
    pairLine P Q x = (1 - x) * pairLine P Q 0 + x * pairLine P Q 1 := by
  unfold pairLine
  ring

private theorem pairLine_at_Q {P Q : Point} (hd : Q.1 - P.1 ≠ 0) :
    pairLine P Q Q.1 = Q.2 := by
  unfold pairLine
  field_simp
  ring

private theorem pairLine_band {s : ℝ} (hs : 9 / 100 ≤ s) (hs' : s ≤ 1 / 10)
    {P Q : Point} (hP : P ∈ leftRegion s) (hQ : Q ∈ leftRegion s)
    (hspan : 2 * s ≤ Q.1 - P.1)
    (hA : sarea (0, 0) P Q ≤ -s) (hB : s ≤ sarea (0, 1) P Q)
    (hC : s ≤ |sarea (1, 1) P Q|) (hD : s ≤ |sarea (1, 0) P Q|)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    s / (Q.1 - P.1) ≤ pairLine P Q x ∧ pairLine P Q x ≤ 1 - s / (Q.1 - P.1) := by
  let d := Q.1 - P.1
  let alpha := s / d
  let z := pairLine P Q 0
  let w := pairLine P Q 1
  have hd : 0 < d := by dsimp [d]; linarith
  have halpha : alpha * d = s := div_mul_cancel₀ _ hd.ne'
  have hzlo : alpha ≤ z := by
    rw [sarea_pairLine hd.ne' (0, 0)] at hA
    apply (div_le_iff₀ hd).2
    change d * (0 - z) ≤ -s at hA
    linarith only [hA]
  have hzhi : z ≤ 1 - alpha := by
    rw [sarea_pairLine hd.ne' (0, 1)] at hB
    suffices alpha ≤ 1 - z by linarith only [this]
    apply (div_le_iff₀ hd).2
    change s ≤ d * (1 - z) at hB
    linarith only [hB]
  have hwa : alpha ≤ |w| := by
    rw [sarea_pairLine hd.ne' (1, 0)] at hD
    change s ≤ |d * (0 - w)| at hD
    rw [abs_mul, abs_of_pos hd, zero_sub, abs_neg] at hD
    exact (div_le_iff₀ hd).2 (by linarith only [hD])
  have hwb : alpha ≤ |1 - w| := by
    rw [sarea_pairLine hd.ne' (1, 1)] at hC
    change s ≤ |d * (1 - w)| at hC
    rw [abs_mul, abs_of_pos hd] at hC
    exact (div_le_iff₀ hd).2 (by linarith only [hC])
  have hQy : Q.2 = (1 - Q.1) * z + Q.1 * w := by
    rw [← pairLine_at_Q hd.ne', pairLine_affine]
  obtain ⟨p₁, p₂, p₃⟩ := hP
  obtain ⟨q₁, q₂, q₃⟩ := hQ
  have hq0 : 0 ≤ Q.1 := by linarith
  have hq1 : 0 ≤ 1 - Q.1 := by linarith
  have not_outer (hc : 2 * Q.1 + alpha + s ≤ 1) : False := by
    have hdist : 2 * d + 3 * s + alpha ≤ 1 := by dsimp [d]; linarith only [hc, p₁]
    have hquad : 2 * d ^ 2 - (1 - 3 * s) * d + s ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_right hdist hd.le, halpha]
    have hdec := mul_nonneg (show 0 ≤ s - 9 / 100 by linarith)
      (show 0 ≤ 14 - 9 * (s + 9 / 100) by linarith)
    have hdisc : 0 < 8 * s - (1 - 3 * s) ^ 2 := by nlinarith only [hdec]
    nlinarith only [hquad, hdisc, sq_nonneg (4 * d - (1 - 3 * s))]
  have hwlo : alpha ≤ w := by
    rcases le_abs'.1 hwa with h | h
    · exact (not_outer (by nlinarith only [hQy, q₂,
        mul_le_mul_of_nonneg_right hzhi hq1, mul_le_mul_of_nonneg_right h hq0])).elim
    · exact h
  have hwhi : w ≤ 1 - alpha := by
    rcases le_abs'.1 hwb with h | h
    · have hh : 1 + alpha ≤ w := by linarith only [h]
      exact (not_outer (by nlinarith only [hQy, q₃,
        mul_le_mul_of_nonneg_right hzlo hq1, mul_le_mul_of_nonneg_right hh hq0])).elim
    · linarith only [h]
  change alpha ≤ pairLine P Q x ∧ pairLine P Q x ≤ 1 - alpha
  rw [pairLine_affine]
  change alpha ≤ (1 - x) * z + x * w ∧ (1 - x) * z + x * w ≤ 1 - alpha
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hzlo hx1, mul_le_mul_of_nonneg_left hwlo hx]
  · nlinarith only [mul_le_mul_of_nonneg_left hzhi hx1, mul_le_mul_of_nonneg_left hwhi hx]

private theorem inner_rotated_box {s q : ℝ} {Z : Point} (r k : Fin 4)
    (hs : 0 ≤ s) (hZ : rotK r Z ∈ leftRegion s) (hq : q ≤ (rotK r Z).1) :
    q ≤ (rotK k Z).2 ∧ (rotK k Z).2 ≤ 1 - q := by
  obtain ⟨hz₁, hz₂, hz₃⟩ := hZ
  fin_cases r <;> fin_cases k <;> simp [rotK] at hq hz₁ hz₂ hz₃ ⊢ <;>
    constructor <;> linarith

private theorem compare_inner {s : ℝ} (hs : 9 / 100 ≤ s) (hs' : s ≤ 1 / 10)
    {P Q Z : Point} (hP : P ∈ leftRegion s) (hQ : Q ∈ leftRegion s) (hZ : Z ∈ unitSquare)
    (hpq : P.1 ≤ Q.1)
    (hA : s ≤ |sarea (0, 0) P Q|) (hB : s ≤ |sarea (0, 1) P Q|)
    (hC : s ≤ |sarea (1, 1) P Q|) (hD : s ≤ |sarea (1, 0) P Q|)
    (hZlo : Q.1 ≤ Z.2) (hZhi : Z.2 ≤ 1 - Q.1) (hPQZ : s ≤ |sarea Z P Q|) :
    8 * s ^ 2 + 10 * s - 1 ≤ 0 := by
  obtain ⟨hleft, htop, hspan⟩ := pair_span hs hs' hP hQ hpq hA hB
  let d := Q.1 - P.1
  let alpha := s / d
  have hd : 0 < d := by dsimp [d]; linarith only [hspan, hs]
  have halpha : alpha * d = s := div_mul_cancel₀ _ hd.ne'
  obtain ⟨hz₁, hz₂, -, -⟩ := hZ
  obtain ⟨hlo, hhi⟩ := pairLine_band hs hs' hP hQ hspan hleft htop hC hD Z.1 hz₁ hz₂
  change alpha ≤ pairLine P Q Z.1 at hlo
  change pairLine P Q Z.1 ≤ 1 - alpha at hhi
  rw [sarea_pairLine hd.ne', abs_mul, abs_of_pos hd] at hPQZ
  change s ≤ d * |Z.2 - pairLine P Q Z.1| at hPQZ
  have habs : |Z.2 - pairLine P Q Z.1| ≤ 1 - Q.1 - alpha :=
    abs_le.2 ⟨by linarith only [hhi, hZlo], by linarith only [hlo, hZhi]⟩
  have hdq : 2 * s ≤ d * (1 - Q.1) := by
    nlinarith only [mul_le_mul_of_nonneg_left habs hd.le, hPQZ, halpha]
  obtain ⟨p₁, p₂, p₃⟩ := hP
  obtain ⟨q₁, q₂, q₃⟩ := hQ
  have hq : Q.1 ≤ 1 / 2 - s := by linarith
  have hd' : d ≤ Q.1 - s := by dsimp [d]; linarith
  have hProd : 2 * s ≤ (Q.1 - s) * (1 - Q.1) :=
    hdq.trans (mul_le_mul_of_nonneg_right hd' (by linarith))
  have hm : 0 ≤ (1 / 2 - s - Q.1) * (1 + s - (Q.1 + (1 / 2 - s))) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hProd, hm]

/-- Two assigned points in a region, ordered by their depth from its side. -/
private structure RegionPair (N : Finset (Fin 10)) (reg : Fin 10 → Fin 4)
    (X : Fin 10 → Point) (r : Fin 4) where
  outer : Fin 10
  inner : Fin 10
  outerMem : outer ∈ N
  innerMem : inner ∈ N
  distinct : outer ≠ inner
  outerRegion : reg outer = r
  innerRegion : reg inner = r
  ordered : (rotK r (X outer)).1 ≤ (rotK r (X inner)).1

private theorem RegionPair.exists_of_two {N : Finset (Fin 10)} {reg : Fin 10 → Fin 4}
    (X : Fin 10 → Point) {r : Fin 4} {p q : Fin 10} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) (hpr : reg p = r) (hqr : reg q = r) : Nonempty (RegionPair N reg X r) := by
  rcases le_total (rotK r (X p)).1 (rotK r (X q)).1 with h | h
  · exact ⟨⟨p, q, hp, hq, hpq, hpr, hqr, h⟩⟩
  · exact ⟨⟨q, p, hq, hp, hpq.symm, hqr, hpr, h⟩⟩

private theorem bound {X : Fin 10 → Point} (hX : ∀ i, X i ∈ unitSquare)
    (hCorner : ∀ c : Fin 4, corner c ∈ Set.range X) : minTriangleArea X ≤ sigma / 2 := by
  classical
  by_contra! hmin
  let s := min (2 * minTriangleArea X) (1 / 10)
  have hsig : sigma < s := lt_min (by linarith only [hmin]) sigma_lt
  have hs : 9 / 100 ≤ s := (sigma_gt.trans hsig).le
  have hs' : s ≤ 1 / 10 := min_le_right _ _
  have hsarea {i j k : Fin 10} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      s ≤ |sarea (X i) (X j) (X k)| :=
    (min_le_left _ _).trans (two_le_abs (minTriangleArea_le X hij hjk hik))
  choose ci hci using hCorner
  have hci_inj : Function.Injective ci := by
    intro i j h
    apply corner_injective
    rw [← hci i, ← hci j, h]
  let N : Finset (Fin 10) := (Finset.univ.image ci)ᶜ
  have hN : N.card = 6 := by
    rw [show N = (Finset.univ.image ci)ᶜ from rfl, Finset.card_compl,
      Finset.card_image_of_injective _ hci_inj]
    decide
  have free_ne_corner {i : Fin 10} (hi : i ∈ N) (c : Fin 4) : i ≠ ci c := by
    intro h
    exact (Finset.mem_compl.mp hi) (h ▸ Finset.mem_image_of_mem ci (Finset.mem_univ c))
  have hreg : ∀ j ∈ N, ∃ r : Fin 4, X j ∈ fcRegion r s := by
    intro j hj
    apply region_of_clearance (X j) (hX j)
    intro c d hcd
    simpa only [hci] using hsarea (hci_inj.ne hcd) (free_ne_corner hj d).symm
      (free_ne_corner hj c).symm
  choose! reg hreg using hreg
  have region_rotated {i : Fin 10} (hi : i ∈ N) {r : Fin 4} (hr : reg i = r) :
      rotK r (X i) ∈ leftRegion s := rotK_region r s (hr ▸ hreg i hi)
  have pivot (r c : Fin 4) {p q : Fin 10} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
      s ≤ |sarea (corner c) (rotK r (X p)) (rotK r (X q))| := by
    calc
      s ≤ |sarea (X (ci (r + c))) (X p) (X q)| :=
        hsarea (free_ne_corner hp _).symm hpq (free_ne_corner hq _).symm
      _ = _ := by rw [← sarea_rotK r, hci, rotK_corner]
  have sep (r : Fin 4) {p q : Fin 10} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q)
      (rp : reg p = r) (rq : reg q = r) : 2 * s ≤ |(rotK r (X q)).1 - (rotK r (X p)).1| := by
    have hp' := region_rotated hp rp
    have hq' := region_rotated hq rq
    rcases le_total (rotK r (X p)).1 (rotK r (X q)).1 with h | h
    · have hspan := (pair_span hs hs' hp' hq' h (pivot r 0 hp hq hpq) (pivot r 1 hp hq hpq)).2.2
      rwa [abs_of_nonneg (sub_nonneg.mpr h)]
    · have hspan := (pair_span hs hs' hq' hp' h (pivot r 0 hq hp hpq.symm)
        (pivot r 1 hq hp hpq.symm)).2.2
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hspan]
  have capacity (r : Fin 4) {p q z : Fin 10} (hp : p ∈ N) (hq : q ∈ N) (hz : z ∈ N)
      (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) (rp : reg p = r) (rq : reg q = r)
      (rz : reg z = r) : False :=
    no_three_left hs (region_rotated hp rp) (region_rotated hq rq) (region_rotated hz rz)
      (sep r hp hq hpq rp rq) (sep r hp hz hpz rp rz) (sep r hq hz hqz rq rz)
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀, heq₀⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset (Fin 4))) (by rw [hN]; decide) (f := reg)
    (fun _ _ => Finset.mem_univ _)
  let M := (N.erase p₀).erase q₀
  have hqerase : q₀ ∈ N.erase p₀ := Finset.mem_erase.mpr ⟨hpq₀.symm, hq₀⟩
  have hM : M.card = 4 := by
    change ((N.erase p₀).erase q₀).card = _
    rw [Finset.card_erase_of_mem hqerase, Finset.card_erase_of_mem hp₀, hN]
  have memM {j : Fin 10} (hj : j ∈ M) : j ∈ N ∧ j ≠ p₀ ∧ j ≠ q₀ := by
    have ⟨e₁, hj'⟩ := Finset.mem_erase.mp hj
    have ⟨e₂, hn⟩ := Finset.mem_erase.mp hj'
    exact ⟨hn, e₂, e₁⟩
  have hother {j : Fin 10} (hj : j ∈ M) : reg j ≠ reg p₀ := by
    intro h
    obtain ⟨hn, e₁, e₂⟩ := memM hj
    exact capacity (reg p₀) hp₀ hq₀ hn hpq₀ e₁.symm e₂.symm rfl heq₀.symm h
  obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁, heq₁⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset (Fin 4)).erase (reg p₀))
    (by rw [hM, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide) (f := reg)
    (fun j hj => Finset.mem_erase.mpr ⟨hother hj, Finset.mem_univ _⟩)
  obtain ⟨L⟩ := RegionPair.exists_of_two X hp₀ hq₀ hpq₀ rfl heq₀.symm
  obtain ⟨R⟩ := RegionPair.exists_of_two X (memM hp₁).1 (memM hq₁).1 hpq₁ rfl heq₁.symm
  have compare {r k : Fin 4} (l : RegionPair N reg X r) (y : RegionPair N reg X k) (hrk : r ≠ k)
      (hDepth : (rotK r (X l.inner)).1 ≤ (rotK k (X y.inner)).1) : False := by
    have hZp : y.inner ≠ l.outer := by
      intro heq
      exact hrk (l.outerRegion.symm.trans ((congrArg reg heq).symm.trans y.innerRegion))
    have hZq : y.inner ≠ l.inner := by
      intro heq
      exact hrk (l.innerRegion.symm.trans ((congrArg reg heq).symm.trans y.innerRegion))
    have hZarea := hsarea hZp l.distinct hZq
    rw [← sarea_rotK r] at hZarea
    have hY := region_rotated y.innerMem y.innerRegion
    obtain ⟨hZlo, hZhi⟩ := inner_rotated_box k r (by linarith only [hs]) hY hDepth
    have hquad := compare_inner hs hs' (region_rotated l.outerMem l.outerRegion)
      (region_rotated l.innerMem l.innerRegion) (rotK_mem r (hX y.inner)) l.ordered
      (pivot r 0 l.outerMem l.innerMem l.distinct) (pivot r 1 l.outerMem l.innerMem l.distinct)
      (pivot r 2 l.outerMem l.innerMem l.distinct) (pivot r 3 l.outerMem l.innerMem l.distinct)
      hZlo hZhi hZarea
    have hp := mul_pos (sub_pos.mpr hsig)
      (show 0 < 8 * (s + sigma) + 10 by linarith only [hs, sigma_gt])
    nlinarith only [hquad, sigma_poly, hp]
  rcases le_total (rotK (reg p₀) (X L.inner)).1 (rotK (reg p₁) (X R.inner)).1 with h | h
  · exact compare L R (hother hp₁).symm h
  · exact compare R L (hother hp₁) h

/-- Ten points including the four square corners have least area at most
`(√33 - 5) / 16`. -/
theorem fourCornersTheorem (X : Fin 10 → Point) (hX : ∀ i, X i ∈ unitSquare)
    (hA : ∃ i, X i = (0, 0)) (hB : ∃ i, X i = (0, 1)) (hC : ∃ i, X i = (1, 1))
    (hD : ∃ i, X i = (1, 0)) : minTriangleArea X ≤ (Real.sqrt 33 - 5) / 16 := by
  have h := bound hX (by
    intro c
    fin_cases c
    · exact hA
    · exact hB
    · exact hC
    · exact hD)
  simpa only [sigma, div_div, show (8 : ℝ) * 2 = 16 by norm_num] using h

/-- Four occupied corners are impossible at the candidate area. -/
theorem minTriangleArea_lt_Astar (X : Fin 10 → Point) (hX : ∀ i, X i ∈ unitSquare)
    (hA : ∃ i, X i = (0, 0)) (hB : ∃ i, X i = (0, 1)) (hC : ∃ i, X i = (1, 1))
    (hD : ∃ i, X i = (1, 0)) : minTriangleArea X < Astar := by
  apply (fourCornersTheorem X hX hA hB hC hD).trans_lt
  simpa only [sigma, div_div, show (8 : ℝ) * 2 = 16 by norm_num] using sigma_half_lt_Astar

end Heilbronn.Ten.FourCorners
