module

public import Heilbronn.Ten.Corners.U3FourSide.Chain
public import Heilbronn.Ten.Corners.U3FourSide.OrderCatalogue
public import Heilbronn.Ten.Corners.U3FourSide.Quadrilateral
public import Heilbronn.Ten.Corners.U3Reflection

/-!
# Four lower vertices on one side of the upper fan

The strip area bounds exclude an interior label. The ear determinants
exclude a single hull chain. The remaining six cyclic orders are the
coefficient rows of U3_FOUR_ONE_SIDE.md.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3FourSide

open U3 ThreeCorners Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)
local notation "r" => (1 - lowerAreaFloor)
local notation "R" => ((31 : ℝ) / 100)

private theorem strip_height : r ≤ R := by
  unfold lowerAreaFloor
  have hs : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [hs]

private theorem stretch (p : Point) (hx : 0 ≤ p.1 ∧ p.1 ≤ 1)
    (hy : 0 ≤ p.2 ∧ p.2 ≤ R) : affineMap 1 0 0 (100 / 31) 0 0 p ∈ unitSquare := by
  obtain ⟨h0, h1⟩ := hx
  obtain ⟨h2, h3⟩ := hy
  change 0 ≤ _ ∧ _ ≤ 1 ∧ 0 ≤ _ ∧ _ ≤ 1
  simp only [affineMap, one_mul, zero_mul, add_zero, zero_add]
  exact ⟨h0, h1, mul_nonneg (by norm_num) h2, by linarith only [h3]⟩

private theorem strip_triangle_false (V : Fin 5 → Point)
    (hx : ∀ i, 0 ≤ (V i).1 ∧ (V i).1 ≤ 1)
    (hy : ∀ i, 0 ≤ (V i).2 ∧ (V i).2 ≤ R)
    (hmin : t ≤ minTriangleArea V) (H : InteriorTriangleCase V) : False := by
  obtain ⟨i, H⟩ := H
  let a := (middleVertices i).1
  let b := (middleVertices i).2.1
  let c := (middleVertices i).2.2
  change InsideTriangle (V b) (V 0) (V a) (V 4) ∧
    InsideTriangle (V c) (V 0) (V a) (V 4) at H
  let f : Fin 5 → Fin 5 := ![0, a, 4, b, c]
  have hf : Function.Injective f := by fin_cases i <;> decide
  have hm : t ≤ minTriangleArea ![V 0, V a, V 4, V b, V c] :=
    min_sub hmin _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  have low := twoInteriorPointLemma _ _ _ _ _ H.1 H.2 t (by norm_num) hm
  let g : Point → Point := affineMap 1 0 0 (100 / 31) 0 0
  have u := triangleArea_le_half_of_mem_unitSquare (g (V 0)) (g (V a)) (g (V 4))
    (stretch _ (hx 0) (hy 0)) (stretch _ (hx a) (hy a)) (stretch _ (hx 4) (hy 4))
  dsimp [g] at u
  rw [triangleArea_affineMap] at u
  norm_num at u
  linarith only [low, u, Real.sqrt_nonneg 3]

private theorem directedArea_abs (forward : Bool) (A B C : Point) :
    |directedArea forward A B C| = |sarea A B C| := by
  cases forward <;> simp [directedArea]

private theorem directed_area_ge {V : Fin 5 → Point} (hm : t ≤ minTriangleArea V)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (dir : Bool) (h : 0 < directedArea dir (V a) (V b) (V c)) :
    σ ≤ directedArea dir (V a) (V b) (V c) := by
  have habs := two_le_abs (area_of_le_min hm a b c hab hbc hac)
  rw [← directedArea_abs dir, abs_of_pos h] at habs
  linarith only [habs]

private theorem quad_floor {Q : Fin 5 → Point} (hmin : t ≤ minTriangleArea Q) (dir : Bool)
    (ha : 0 < directedArea dir (Q 0) (Q 1) (Q 4))
    (hb : 0 < directedArea dir (Q 1) (Q 2) (Q 4))
    (hc : 0 < directedArea dir (Q 2) (Q 3) (Q 4))
    (hd : 0 < directedArea dir (Q 3) (Q 0) (Q 4)) :
    2 * (1 + Real.sqrt 2) * σ ≤ |sarea (Q 0) (Q 1) (Q 2) + sarea (Q 0) (Q 2) (Q 3)| := by
  let f (i j k : Fin 5) := directedArea dir (Q i) (Q j) (Q k)
  have h0 := directed_area_ge hmin 0 1 4 (by decide) (by decide) (by decide) dir ha
  have h1 := directed_area_ge hmin 1 2 4 (by decide) (by decide) (by decide) dir hb
  have h2 := directed_area_ge hmin 2 3 4 (by decide) (by decide) (by decide) dir hc
  have h3 := directed_area_ge hmin 3 0 4 (by decide) (by decide) (by decide) dir hd
  have hδ (i j : Fin 5) (hij : i ≠ j) (hj4 : j ≠ 4) (hi4 : i ≠ 4) : σ ≤ |f i j 4| := by
    rw [show f i j 4 = directedArea dir (Q i) (Q j) (Q 4) from rfl, directedArea_abs]
    have h := two_le_abs (area_of_le_min hmin i j 4 hij hj4 hi4)
    linarith only [h]
  have hid : f 0 2 4 * f 1 3 4 = f 0 1 4 * f 2 3 4 - f 1 2 4 * f 3 0 4 := by
    cases dir <;> simp [f, directedArea] <;> unfold sarea <;> ring
  have low := star4_core (show 0 < σ by norm_num) h0 h1 h2 h3
    (hδ 0 2 (by decide) (by decide) (by decide)) (hδ 1 3 (by decide) (by decide) (by decide)) hid
  have he : f 0 1 4 + f 1 2 4 + f 2 3 4 + f 3 0 4 =
      if dir then sarea (Q 0) (Q 1) (Q 2) + sarea (Q 0) (Q 2) (Q 3)
      else -(sarea (Q 0) (Q 1) (Q 2) + sarea (Q 0) (Q 2) (Q 3)) := by
    cases dir <;> simp [f, directedArea] <;> unfold sarea <;> ring
  rw [he] at low
  cases dir <;> simp at low
  · linarith only [low, neg_le_abs (sarea (Q 0) (Q 1) (Q 2) + sarea (Q 0) (Q 2) (Q 3))]
  · linarith only [low, le_abs_self (sarea (Q 0) (Q 1) (Q 2) + sarea (Q 0) (Q 2) (Q 3))]

private theorem strip_quad_false (V : Fin 5 → Point) (hA : V 0 = (0, 0))
    (hmin : t ≤ minTriangleArea V) (H : InteriorQuadrilateralCase V)
    (hstrip : ∀ i : Fin 3,
      StripTriple r (V (middleVertices i).2.1) (V (middleVertices i).2.2) (V 4)) : False := by
  obtain ⟨i, second, dir, H⟩ := H
  let x := (middleVertices i).1
  let b := (middleVertices i).2.1
  let c := (middleVertices i).2.2
  let d := if second then (4 : Fin 5) else c
  let e := if second then c else 4
  let f : Fin 5 → Fin 5 := ![0, b, d, e, x]
  let Q : Fin 5 → Point := V ∘ f
  have hf : Function.Injective f := by fin_cases i <;> cases second <;> decide
  have hm : t ≤ minTriangleArea Q := min_sub hmin Q f (by decide) hf (fun _ => rfl)
  have low := quad_floor hm dir H.1 H.2.1 H.2.2.1 H.2.2.2
  change 2 * (1 + Real.sqrt 2) * σ ≤ |sarea (V 0) (V b) (V d) + sarea (V 0) (V d) (V e)| at low
  rw [hA] at low
  have up : |sarea (0, 0) (V b) (V d) + sarea (0, 0) (V d) (V e)| ≤ stripQuadBound r := by
    cases second
    · exact first_order_bound strip_height (hstrip i)
    · exact second_order_bound strip_height (hstrip i)
  exact (not_le_of_gt stripQuadBound_lt_one_inside) (low.trans up)

/-- Four lower points on the A side contradict the minimum-area bound. -/
theorem four_A_side_false {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hc : (lowerA P y).ncard = 4) : False := by
  obtain ⟨g, hg, hmono⟩ := exists_ordered F hc
  let X (i : Fin 4) := P (freeIndex (g i))
  let V : Fin 5 → Point := vertices X
  have hm : t ≤ minTriangleArea V := ordered_min_area F g hmono
  have hsquare (i : Fin 5) : V i ∈ unitSquare := by
    fin_cases i
    · norm_num [V, vertices, unitSquare]
    all_goals exact F.square _
  have hy (i : Fin 5) : 0 ≤ (V i).2 ∧ (V i).2 ≤ r := by
    have hzero : (0 : ℝ) ≤ r := (F.square (freeIndex (g 0))).2.2.1.trans
      (lower_height_of_A_side F (hg 0))
    refine ⟨(hsquare i).2.2.1, ?_⟩
    fin_cases i
    · exact hzero
    all_goals exact lower_height_of_A_side F (hg _)
  have hpair (i j : Fin 4) (hij : i < j) :
      σ ≤ sarea (0, 1) (X i) (X j) ∧ σ ≤ sarea (1, 1) (X i) (X j) ∧
        σ ≤ (X j).1 - (X i).1 := by
    have h : g i ≠ g j := by
      intro he
      have hlt := hmono hij
      simp only [he] at hlt
      exact lt_irrefl _ hlt
    have hp := ordered_pair_A_side F (hg i) (hg j) h (hmono hij).le
    rwa [F.anchorB, F.anchorC] at hp
  have hclear (i : Fin 4) : σ ≤ (X i).1 ∧ (X i).2 + σ ≤ (X i).1 := by
    have h := lower_clearances F (hg i).1
    exact ⟨h.1, by linarith only [h.2]⟩
  have hgap (i : Fin 4) : σ ≤ (V i.succ).1 - (V i.castSucc).1 := by
    fin_cases i
    · simpa [V, vertices] using (hclear 0).1
    · exact (hpair 0 1 (by decide)).2.2
    · exact (hpair 1 2 (by decide)).2.2
    · exact (hpair 2 3 (by decide)).2.2
  have hvmono : StrictMono fun i => (V i).1 := Fin.strictMono_iff_lt_succ.mpr (fun i =>
    by linarith only [hgap i])
  have hn a b c ha hb hc := sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) hm) a b c ha hb hc
  have hstrip (i : Fin 3) :
      StripTriple r (V (middleVertices i).2.1) (V (middleVertices i).2.2) (V 4) := by
    refine ⟨hy _, hy _, hy _, ?_, ?_, ?_, ?_, ?_, (hsquare 4).2.1, ?_, ?_⟩
    · fin_cases i <;> exact (hclear _).2
    · fin_cases i <;> exact (hclear _).2
    · exact (hclear 3).2
    · exact (hvmono (show (middleVertices i).2.1 < (middleVertices i).2.2 by fin_cases i <;> decide)).le
    · exact (hvmono (show (middleVertices i).2.2 < 4 by fin_cases i <;> decide)).le
    · fin_cases i
      · exact (hpair 2 3 (by decide)).1
      · exact (hpair 2 3 (by decide)).1
      · exact (hpair 1 3 (by decide)).1
    · fin_cases i
      · exact (hpair 2 3 (by decide)).2.1
      · exact (hpair 2 3 (by decide)).2.1
      · exact (hpair 1 3 (by decide)).2.1
  have hyR (i : Fin 5) : 0 ≤ (V i).2 ∧ (V i).2 ≤ R := ⟨(hy i).1, (hy i).2.trans strip_height⟩
  rcases sorted_hull_cases V hvmono hn with hT | hQ | hChain | ⟨o, hO⟩
  · exact strip_triangle_false V (fun i => ⟨(hsquare i).1, (hsquare i).2.1⟩) hyR hm hT
  · exact strip_quad_false V rfl hm hQ hstrip
  · obtain ⟨dir, h1, h2, h3⟩ := hChain
    have hD : (V 4).1 - (V 0).1 ≤ 1 := by linarith only [(hsquare 4).2.1, (hsquare 0).1]
    have q1 := directed_area_ge hm 0 1 2 (by decide) (by decide) (by decide) dir h1
    have q2 := directed_area_ge hm 1 2 3 (by decide) (by decide) (by decide) dir h2
    have q3 := directed_area_ge hm 2 3 4 (by decide) (by decide) (by decide) dir h3
    cases dir
    · exact negative_chain_false V hyR hD (hgap 0) (hgap 1) (hgap 2) (hgap 3) q1 q2 q3
    · exact positive_chain_false V hyR hD (hgap 0) (hgap 1) (hgap 2) (hgap 3) q1 q2 q3
  · exact actual_checked_order_false F g hg hmono o hO


/-- Four lower points on the C side contradict the minimum-area bound. -/
theorem four_C_side_false {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hc : (lowerC P y).ncard = 4) : False := by
  obtain ⟨Q, F', hs, -, -⟩ := mirror_fan F
  exact four_A_side_false F' (hs ▸ hc)

/-- The distributed upper fan leaves the three positive splits of the
four lower labels between the two sides of BY. -/
theorem positive_fan_splits {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z) :
    ((lowerA P y).ncard = 1 ∧ (lowerC P y).ncard = 3) ∨
    ((lowerA P y).ncard = 2 ∧ (lowerC P y).ncard = 2) ∨
    ((lowerA P y).ncard = 3 ∧ (lowerC P y).ncard = 1) := by
  have h := fan_counts F
  have ha : (lowerA P y).ncard ≠ 4 := fun h => four_A_side_false F h
  have hc : (lowerC P y).ncard ≠ 4 := fun h => four_C_side_false F h
  omega

/-- Exclusion of a specified distribution of the four lower labels. -/
def ExcludesSplit (a c : ℕ) : Prop :=
  ∀ (Q : Fin 10 → Point) (x y z : Fin 7), FanGeometry Q x y z →
    (lowerA Q y).ncard = a → (lowerC Q y).ncard = c → False

/-- Only the three/one and two/two splits are needed to exclude Type III. -/
theorem isTypeIII_exclusion_of_fan_cases (threeOne : ExcludesSplit 3 1) (twoTwo : ExcludesSplit 2 2)
    {P : Fin 10 → Point} (hIII : IsTypeIII P) : minTriangleArea P < Astar := by
  apply isTypeIII_exclusion_of_cases _ hIII
  intro Q hQ hcount hd
  obtain ⟨T, U, V, W, X, Y, Z, hT, hU, hV, hW, hX, hY, hZ, rfl⟩ := hQ.1
  let Q := typeIIIConfig T U V W X Y Z
  change minTriangleArea Q < Astar
  have hs : ∀ i, Q i ∈ unitSquare := by
    intro i
    fin_cases i
    · norm_num [Q, typeIIIConfig, unitSquare]
    · norm_num [Q, typeIIIConfig, unitSquare]
    · norm_num [Q, typeIIIConfig, unitSquare]
    exacts [hT, hU, hV, hW, hX, hY, hZ]
  by_contra! hm
  obtain ⟨x, y, z, F⟩ := exists_fan hs rfl rfl rfl hm hcount hd
  rcases positive_fan_splits F with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩
  · obtain ⟨M, F', he, -, -⟩ := mirror_fan F
    have hM : (lowerA M y).ncard = 3 := he ▸ hc
    have hsum := fan_counts F'
    exact threeOne M z y x F' hM (by omega)
  · exact twoTwo Q x y z F ha hc
  · exact threeOne Q x y z F ha hc

end Heilbronn.Ten.Corners.U3FourSide
