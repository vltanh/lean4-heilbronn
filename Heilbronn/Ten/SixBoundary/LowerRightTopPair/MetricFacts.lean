module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.BoxIntersection
public import Heilbronn.Common.AreaHull

/-! Bounds used as factors in the BRTT coordinate replays. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Cover SignTrace
open LowerUpperPairSide (pointAt)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "W" => pointAt a h b c e f X

theorem Setting.lower_sum (S : Setting a h b c e f X) {M : ℝ} (hprod : h*c ≤ M) :
    (X 0).1 + (X 0).2 ≤ 1-s/M := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := S.anchors
  have hhc := mul_pos (ha.trans hah) (hb.trans hbc)
  have h₁ := mul_nonneg (mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hc.le)) (S.free_open 0).1.le
  have h₂ := mul_nonneg (mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hh.le)) (S.free_open 0).2.2.1.le
  have hp : s ≤ (h*c)*(1-((X 0).1 + (X 0).2)) := by nlinarith only [S.lower_diag,h₁,h₂]
  have hq := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hp) hhc.le
  have hv := (div_le_iff₀ (hhc.trans_le hprod)).2
    (show s ≤ (1-((X 0).1 + (X 0).2))*M by
      nlinarith only [hp,mul_le_mul_of_nonneg_right hprod hq.le])
  linarith only [hv]

theorem Setting.upper_quad_cap (S : Setting a h b c e f X) : (h-e)*(c-f) ≤ 1-2*s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hceh,_,hefh⟩ := Nine.SixBoundaryHull.anchor_triples S.anchors
  have h₁ := S.domain.abs_clearance (a := 2) (b := 3) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := S.domain.abs_clearance (a := 3) (b := 4) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea (c,0) (1,e) (0,h)| at h₁
  change s ≤ |sarea (1,e) (f,1) (0,h)| at h₂
  rw [abs_of_pos hceh] at h₁
  rw [abs_of_pos hefh] at h₂
  unfold sarea at h₁ h₂
  nlinarith only [h₁,h₂]

theorem Setting.anchor_caps (S : Setting a h b c e f X) :
    sarea (W 0) (W 1) (W 2) ≤ c-b ∧ sarea (W 0) (W 1) (W 3) ≤ e ∧
    sarea (W 0) (W 1) (W 4) ≤ f ∧ sarea (W 0) (W 1) (W 5) ≤ b ∧
    sarea (W 0) (W 2) (W 4) ≤ c ∧ sarea (W 0) (W 2) (W 5) ≤ h-a ∧
    sarea (W 0) (W 3) (W 4) ≤ 1-a ∧ sarea (W 1) (W 2) (W 5) ≤ h ∧
    sarea (W 1) (W 2) (W 5) ≤ c-b ∧ sarea (W 1) (W 3) (W 4) ≤ 1-b ∧
    sarea (W 2) (W 3) (W 4) ≤ 1-f ∧ sarea (W 3) (W 4) (W 5) ≤ 1-e := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have ha₁ := hah.trans hh
  have hb₁ := hbc.trans hc
  have he₀ := ha.trans_le hae
  have he₁ := heh.trans_lt hh
  have hf₀ := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  norm_num [pointAt,LowerUpperPairSide.cloud,sarea]
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁.le) (sub_nonneg.mpr hbc.le)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hb₁.le) (sub_nonneg.mpr hae)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁.le) (sub_nonneg.mpr hbf)],
    by nlinarith only [mul_nonneg hb.le (show 0 ≤ 1-h+a by linarith only [ha,hh])],
    by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hfc)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hah.le)],
    by nlinarith only [mul_nonneg hf₀.le (sub_nonneg.mpr hae)],
    by nlinarith only [mul_nonneg (ha.trans hah).le (show 0 ≤ 1-(c-b) by linarith only [hb,hc])],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hbc.le)],
    by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr hbf)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr he₁.le) (sub_nonneg.mpr hfc)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr heh)]⟩

theorem area_of_contained_triangle {A B C P Q R : Point}
    (hP : P ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hQ : Q ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hR : R ∈ convexHull ℝ ({A,B,C} : Set Point)) : |sarea P Q R| ≤ |sarea A B C| := by
  apply abs_sarea_le_convexHull hR
  intro r hr
  rw [sarea_cycle r P Q]
  apply abs_sarea_le_convexHull hQ
  intro q hq
  rw [sarea_cycle q r P]
  apply abs_sarea_le_convexHull hP
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq hr
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rcases hr with hr | hr | hr <;>
    subst p <;> subst q <;> subst r
  all_goals
    first
    | simpa only [sarea_self₁₂,sarea_self₁₃,sarea_self₂₃,abs_zero] using abs_nonneg (sarea A B C)
    | exact le_rfl
    | rw [abs_le]
      have hl := neg_le_abs (sarea A B C)
      have hu := le_abs_self (sarea A B C)
      unfold sarea at hl hu ⊢
      constructor <;> nlinarith only [hl,hu]

def pointInAnchor (tb : List SFact) (cap : Bracket) (i : ℕ) : Bool :=
  decide (i = cap.1 ∨ i = cap.2.1 ∨ i = cap.2.2) || OneCorner.Pentagon.triangleInside tb cap true i

theorem pointInAnchor_sound {V : ℕ → Point} {tb : List SFact} {cap : Bracket} {i : ℕ}
    (ht : AllHold (SFact.Holds V) tb) (hp : pointInAnchor tb cap i = true) :
    V i ∈ convexHull ℝ ({V cap.1,V cap.2.1,V cap.2.2} : Set Point) := by
  simp only [pointInAnchor,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with hp | hp
  · rcases hp with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)
  · rcases OneCorner.Pentagon.triangleInside_sound ht hp with ht' | ht'
    · exact mem_convexHull_of_inTriangle ht'
    · have he : ({V cap.1,V cap.2.1,V cap.2.2} : Set Point) = {V cap.1,V cap.2.2,V cap.2.1} := by
        ext z
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        tauto
      rw [he]
      exact mem_convexHull_of_inTriangle ht'

theorem triangleInAnchor_cap {V : ℕ → Point} {tb : List SFact} {cap t : Bracket}
    (ht : AllHold (SFact.Holds V) tb) (hcap : cap.read tb = some true)
    (hp : (pointInAnchor tb cap t.1 && pointInAnchor tb cap t.2.1 && pointInAnchor tb cap t.2.2) = true) :
    |t.eval V| ≤ cap.eval V := by
  rw [Bool.and_eq_true,Bool.and_eq_true] at hp
  have hv := area_of_contained_triangle (pointInAnchor_sound ht hp.1.1)
    (pointInAnchor_sound ht hp.1.2) (pointInAnchor_sound ht hp.2)
  change |t.eval V| ≤ |cap.eval V| at hv
  have hc : 0 < cap.eval V := Bracket.read_sound ht hcap
  rwa [abs_of_pos hc] at hv

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
