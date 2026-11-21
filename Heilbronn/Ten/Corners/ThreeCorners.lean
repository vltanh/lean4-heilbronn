module

public import Heilbronn.Ten.Hulls.TriangleOccupancy
public import Heilbronn.Ten.Hulls.ClusteredTriangle
public import Heilbronn.Ten.Setup.Families
public import Heilbronn.Ten.Corners.FourCorners
public import Heilbronn.Ten.Corners.EndpointSeven
public import Heilbronn.Ten.Construction.Parameters

/-!
# Three occupied corners

For the normalized Type III anchors the diagonal AC partitions the seven free points.
The global triangle-occupancy bound leaves at most three above the diagonal.
See NORMALIZATION.md, §7 and THREE_CORNERS_COMPLETE.md.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.ThreeCorners

/-- The label in a Type III configuration of one of its seven free points. -/
def freeIndex (i : Fin 7) : Fin 10 := Fin.natAdd 3 i

/-- The free points of a canonical Type III configuration above the occupied diagonal. -/
def upperPoints (P : Fin 10 → Point) : Set (Fin 7) :=
  {i | (P (freeIndex i)).1 < (P (freeIndex i)).2}

/-- The free points of a canonical Type III configuration below the occupied diagonal. -/
def lowerPoints (P : Fin 10 → Point) : Set (Fin 7) :=
  {i | (P (freeIndex i)).2 < (P (freeIndex i)).1}

/-- The number of free points strictly above the diagonal. -/
def upperCount (P : Fin 10 → Point) : ℕ := (upperPoints P).ncard

/-- A canonical Type III configuration with exactly three occupied corners. -/
def IsExactlyThree (P : Fin 10 → Point) : Prop :=
  IsTypeIII P ∧ ¬ Normalization.Occupied P (1, 0)

private theorem freeIndex_ne (i : Fin 7) :
    freeIndex i ≠ 0 ∧ freeIndex i ≠ 1 ∧ freeIndex i ≠ 2 := by
  fin_cases i <;> decide

/-- The three occupied corners exclude the boundary and diagonal in their upper triangle. -/
theorem upper_inside {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hB : P 1 = (0, 1)) (hC : P 2 = (1, 1))
    (hpos : 0 < minTriangleArea P) {i : Fin 7} (hi : i ∈ upperPoints P) :
    InTriangle (P (freeIndex i)) (P 0) (P 2) (P 1) := by
  obtain ⟨hiA, hiB, hiC⟩ := freeIndex_ne i
  have hleft := sarea_ne_zero_of_min_pos hpos 0 1 (freeIndex i) (by decide) hiB.symm hiA.symm
  have htop := sarea_ne_zero_of_min_pos hpos 1 2 (freeIndex i) (by decide) hiC.symm hiB.symm
  rw [hA, hB] at hleft
  rw [hB, hC] at htop
  rw [hA, hB, hC]
  obtain ⟨hx0, -, -, hy1⟩ := hP (freeIndex i)
  change (P (freeIndex i)).1 < (P (freeIndex i)).2 at hi
  simp [InTriangle, sarea] at hleft htop ⊢
  refine ⟨by linarith, ?_, ?_⟩
  · exact lt_of_le_of_ne hy1 (by rintro e; apply htop; rw [e]; norm_num)
  · exact lt_of_le_of_ne hx0 (fun h => hleft h.symm)

/-- No free point lies on the diagonal joining the first and third corners. -/
theorem lowerPoints_eq_compl_upperPoints {P : Fin 10 → Point}
    (hA : P 0 = (0, 0)) (hC : P 2 = (1, 1)) (hpos : 0 < minTriangleArea P) :
    lowerPoints P = (upperPoints P)ᶜ := by
  ext i
  change (P (freeIndex i)).2 < (P (freeIndex i)).1 ↔
    ¬ (P (freeIndex i)).1 < (P (freeIndex i)).2
  obtain ⟨hiA, -, hiC⟩ := freeIndex_ne i
  have hd := sarea_ne_zero_of_min_pos hpos 0 2 (freeIndex i) (by decide) hiC.symm hiA.symm
  rw [hA, hC] at hd
  have hne : (P (freeIndex i)).2 ≠ (P (freeIndex i)).1 := by
    intro h
    apply hd
    simp [sarea, h]
  exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne⟩

/-- The two diagonal classes partition the seven free indices. -/
theorem lower_count_add_upper_count {P : Fin 10 → Point}
    (hA : P 0 = (0, 0)) (hC : P 2 = (1, 1)) (hpos : 0 < minTriangleArea P) :
    (lowerPoints P).ncard + upperCount P = 7 := by
  rw [lowerPoints_eq_compl_upperPoints hA hC hpos, upperCount, Set.ncard_compl_add_ncard]
  simp

/-- The entire Type III range with four or more upper points is impossible at
the rational threshold. -/
theorem upperCount_le_three {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hB : P 1 = (0, 1)) (hC : P 2 = (1, 1))
    (hmin : 93 / 2000 ≤ minTriangleArea P) : upperCount P ≤ 3 := by
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  have hccw : 0 < sarea (P 0) (P 2) (P 1) := by rw [hA, hB, hC]; norm_num [sarea]
  refine le_trans (Set.ncard_le_ncard_of_injOn freeIndex
    (fun i hi => upper_inside hP hA hB hC hpos hi) ?_) (TriangleOccupancy.ncard_inside_le_three hP hmin hccw)
  exact (Fin.natAdd_injective 7 3).injOn

/-- In a competitive normalized configuration the upper count is 0, 1, 2, or 3. -/
theorem upperCount_cases {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hB : P 1 = (0, 1)) (hC : P 2 = (1, 1))
    (hmin : Astar ≤ minTriangleArea P) :
    upperCount P = 0 ∨ upperCount P = 1 ∨ upperCount P = 2 ∨ upperCount P = 3 := by
  have h := upperCount_le_three hP hA hB hC (threshold_lt_Astar.le.trans hmin)
  omega

/-- Select free points below the diagonal and adjoin its two occupied endpoints. -/
theorem exists_endpoint_subconfiguration {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hC : P 2 = (1, 1)) {r : ℕ}
    (hr : 1 ≤ r) (hcount : r ≤ (lowerPoints P).ncard) :
    ∃ Q : Fin (2 + r) → Point, (∀ i, Q i ∈ Nine.CornerFamilies.lowerTriangle) ∧
      Q 0 = (0, 0) ∧ Q 1 = (1, 1) ∧ minTriangleArea P ≤ minTriangleArea Q := by
  classical
  have hle : Fintype.card (Fin r) ≤ (lowerPoints P).toFinset.card := by
    simpa only [Fintype.card_fin, Set.ncard_eq_toFinset_card'] using hcount
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hle
  have hlow (i : Fin r) : g i ∈ lowerPoints P := by
    have hi : g i ∈ (lowerPoints P).toFinset := hg (Set.mem_range_self i)
    exact Set.mem_toFinset.mp hi
  let left : Fin 2 → Fin 10 := ![0, 2]
  let right : Fin r → Fin 10 := fun i => freeIndex (g i)
  let p : Fin (2 + r) → Fin 10 := Fin.append left right
  have hleft : Function.Injective left := by decide
  have hright : Function.Injective right := (Fin.natAdd_injective 7 3).comp g.injective
  have hsep (i : Fin 2) (j : Fin r) : left i ≠ right j := by
    obtain ⟨h0, -, h2⟩ := freeIndex_ne (g j)
    fin_cases i
    · exact h0.symm
    · exact h2.symm
  have hp : Function.Injective p := Fin.append_injective_iff.mpr ⟨hleft, hright, hsep⟩
  let Q := P ∘ p
  have hQ (i : Fin (2 + r)) : Q i ∈ Nine.CornerFamilies.lowerTriangle := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [show Q (Fin.castAdd r j) = P (left j) by simp [Q, p]]
      fin_cases j
      · change P 0 ∈ Nine.CornerFamilies.lowerTriangle
        rw [hA]
        norm_num [Nine.CornerFamilies.lowerTriangle]
      · change P 2 ∈ Nine.CornerFamilies.lowerTriangle
        rw [hC]
        norm_num [Nine.CornerFamilies.lowerTriangle]
    · change P (p (Fin.natAdd 2 j)) ∈ Nine.CornerFamilies.lowerTriangle
      rw [show p (Fin.natAdd 2 j) = right j from Fin.append_right left right j]
      have hj : (P (right j)).2 < (P (right j)).1 := hlow j
      exact ⟨(hP _).2.2.1, hj.le, (hP _).2.1⟩
  have hA' : Q 0 = (0, 0) := by
    rw [show (0 : Fin (2 + r)) = Fin.castAdd r 0 by ext; simp]
    simpa [Q, p, left] using hA
  have hC' : Q 1 = (1, 1) := by
    rw [show (1 : Fin (2 + r)) = Fin.castAdd r 1 by
      ext
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + r)]]
    simpa [Q, p, left] using hC
  exact ⟨Q, hQ, hA', hC', le_min_comp (by omega) P hp⟩

/-- A normalized configuration whose upper count is zero or one has six points
below the diagonal. Together with the two diagonal endpoints these contradict the
eight-point endpoint theorem. -/
theorem minTriangleArea_lt_of_upperCount_le_one {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hC : P 2 = (1, 1)) (hu : upperCount P ≤ 1) :
    minTriangleArea P < Astar := by
  by_contra! h
  have hcount : 6 ≤ (lowerPoints P).ncard := by
    have := lower_count_add_upper_count hA hC (Astar_pos.trans_le h)
    omega
  obtain ⟨Q, hQ, hA', hC', harea⟩ := exists_endpoint_subconfiguration hP hA hC (by norm_num) hcount
  have hb := Endpoint.endpoint_eight Q hQ 0 1 hA' hC'
  linarith only [h, harea, hb, threshold_lt_Astar]

/-- With exactly two upper points, the two diagonal endpoints and the five lower
points contradict the seven-point endpoint theorem. -/
theorem minTriangleArea_lt_of_upperCount_eq_two {P : Fin 10 → Point}
    (hP : ∀ i, P i ∈ unitSquare) (hA : P 0 = (0, 0)) (hC : P 2 = (1, 1))
    (hu : upperCount P = 2) : minTriangleArea P < Astar := by
  by_contra! h
  have hcount : 5 ≤ (lowerPoints P).ncard := by
    have := lower_count_add_upper_count hA hC (Astar_pos.trans_le h)
    omega
  obtain ⟨Q, hQ, hA', hC', harea⟩ := exists_endpoint_subconfiguration hP hA hC (by norm_num) hcount
  have hb := EndpointSeven.endpoint_seven Q hQ 0 1 hA' hC'
  linarith only [h, harea, hb, threshold_lt_Astar]

/-- Three distinct upper points in the distributed placement. For upper count three
these indices select the entire upper triple. The outer triangle is ordered
counterclockwise as A,C,B. -/
def DistributedUpper (P : Fin 10 → Point) : Prop :=
  ∃ i j k : Fin 7, i ∈ upperPoints P ∧ j ∈ upperPoints P ∧ k ∈ upperPoints P ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Nine.CornerFamilies.Distributed (P 0) (P 2) (P 1)
      (P (freeIndex i)) (P (freeIndex j)) (P (freeIndex k))

/-- A competitive upper triple must be distributed. A clustered triple in the
occupied triangle gives an actual triangle below the rational threshold. -/
theorem distributed_upper_of_competitive {P : Fin 10 → Point}
    (hP : ∀ i, P i ∈ unitSquare) (hA : P 0 = (0, 0)) (hB : P 1 = (0, 1)) (hC : P 2 = (1, 1))
    (hcount : upperCount P = 3) (hmin : Astar ≤ minTriangleArea P) :
    DistributedUpper P := by
  obtain ⟨i, j, k, hij, hik, hjk, hset⟩ := Set.ncard_eq_three.mp hcount
  have hi : i ∈ upperPoints P := by simp [hset]
  have hj : j ∈ upperPoints P := by simp [hset]
  have hk : k ∈ upperPoints P := by simp [hset]
  refine ⟨i, j, k, hi, hj, hk, hij, hik, hjk, ?_⟩
  by_contra hc
  have hpos := Astar_pos.trans_le hmin
  have hI := upper_inside hP hA hB hC hpos hi
  have hJ := upper_inside hP hA hB hC hpos hj
  have hK := upper_inside hP hA hB hC hpos hk
  have key := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl hI) (Or.inl hJ) (Or.inl hK) hc
  obtain ⟨hi0, hi1, hi2⟩ := freeIndex_ne i
  obtain ⟨hj0, hj1, hj2⟩ := freeIndex_ne j
  obtain ⟨hk0, hk1, hk2⟩ := freeIndex_ne k
  have inj : Function.Injective freeIndex := Fin.natAdd_injective 7 3
  have nij := inj.ne hij
  have nik := inj.ne hik
  have njk := inj.ne hjk
  have hsub : minTriangleArea P ≤ minTriangleArea
      ![P 0, P 2, P 1, P (freeIndex i), P (freeIndex j), P (freeIndex k)] :=
    min_sub (le_refl _) _ ![0, 2, 1, freeIndex i, freeIndex j, freeIndex k] (by decide) (by
      rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      tauto) (fun a => by fin_cases a <;> rfl)
  have harea : triangleArea (P 0) (P 2) (P 1) = 1 / 2 := by
    rw [hA, hB, hC]
    norm_num [triangleArea_eq, sarea]
  rw [harea] at key
  linarith only [hmin, hsub, key, threshold_lt_Astar]

/-- The Type III assembly reduces to the exactly-three-corner case with three
distributed upper points. Four occupied corners are covered by FourCorners, upper counts
at least four by TriangleOccupancy, and upper counts below three by the
endpoint theorems. -/
theorem isTypeIII_exclusion_of_cases
    (threeUpper : ∀ Q, IsExactlyThree Q → upperCount Q = 3 → DistributedUpper Q →
      minTriangleArea Q < Astar)
    {P : Fin 10 → Point} (hIII : IsTypeIII P) : minTriangleArea P < Astar := by
  obtain ⟨T, U, V, W, X, Y, Z, hT, hU, hV, hW, hX, hY, hZ, rfl⟩ := hIII
  let Q := typeIIIConfig T U V W X Y Z
  have hA : Q 0 = (0, 0) := rfl
  have hB : Q 1 = (0, 1) := rfl
  have hC : Q 2 = (1, 1) := rfl
  have hQ : ∀ i, Q i ∈ unitSquare := by
    intro i
    fin_cases i
    · norm_num [Q, typeIIIConfig, unitSquare]
    · norm_num [Q, typeIIIConfig, unitSquare]
    · norm_num [Q, typeIIIConfig, unitSquare]
    exacts [hT, hU, hV, hW, hX, hY, hZ]
  by_cases hD : Normalization.Occupied Q (1, 0)
  · exact FourCorners.minTriangleArea_lt_Astar Q hQ ⟨0, hA⟩ ⟨1, hB⟩ ⟨2, hC⟩ hD
  · have h3 : IsExactlyThree Q := ⟨⟨T, U, V, W, X, Y, Z, hT, hU, hV, hW, hX, hY, hZ, rfl⟩, hD⟩
    by_contra! h
    have hcount := upperCount_le_three hQ hA hB hC (threshold_lt_Astar.le.trans h)
    by_cases h1 : upperCount Q ≤ 1
    · exact (not_lt_of_ge h) (minTriangleArea_lt_of_upperCount_le_one hQ hA hC h1)
    by_cases h2 : upperCount Q = 2
    · exact (not_lt_of_ge h) (minTriangleArea_lt_of_upperCount_eq_two hQ hA hC h2)
    · have hcount3 : upperCount Q = 3 := by omega
      exact (not_lt_of_ge h) (threeUpper Q h3 hcount3
        (distributed_upper_of_competitive hQ hA hB hC hcount3 h))

end Heilbronn.Ten.ThreeCorners
