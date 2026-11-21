module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MetricGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Determinants

/-! The doubled-area cost of four indicated points in a convex quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace
open Nine.QuadrilateralHull (InQuad ConvexQuad)
open Nine.CornerFamilies (sevenConfig)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)
local notation "κ" => ((933 : ℝ) / 125)
local notation "γ" => ((4427 : ℝ) / 500)

theorem validList {ls : List ℕ} : validLabels ls = true ↔ (∀ i ∈ ls, i < 10) ∧ ls.Nodup := by
  simp [validLabels,Bool.and_eq_true,List.all_eq_true]

theorem triangle_four_false (F : Frame) {a b c : ℕ} {v : Fin 4 → ℕ}
    (ht : validLabels ([a,b,c] ++ List.ofFn v) = true)
    (hv : ∀ i, InTriangle (F.cloud (v i)) (F.cloud a) (F.cloud b) (F.cloud c)) : False := by
  let g := Fin.append (![a,b,c] : Fin 3 → ℕ) v
  have eq : List.ofFn g = [a,b,c] ++ List.ofFn v := by
    rw [show g = Fin.append ![a,b,c] v from rfl, List.ofFn_fin_append]
    rfl
  have fl := F.cloud_sub_floor (by decide : 3 ≤ 7) g (by rwa [eq])
  have floor : τ ≤ minTriangleArea (sevenConfig (F.cloud a) (F.cloud b) (F.cloud c) (F.cloud ∘ v)) := by
    convert fl using 2
    funext i
    fin_cases i <;> rfl
  have q := TriangleOccupancy.fourInteriorPointBound _ _ _ _ (by norm_num : 0 < τ) hv floor
  have cap := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare _ _ _
    (F.cloud_square a) (F.cloud_square b) (F.cloud_square c)
  have r : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [cap,q,r]

def triangleListCost : ℕ → ℝ
  | 0 => σ
  | 1 => 3*σ
  | 2 => κ*σ
  | _ => γ*σ

private theorem triangle_list_cost (F : Frame) {a b c : ℕ} {ls : List ℕ}
    (hne : ls.length ≤ 3) (check : validLabels (a::b::c::ls) = true)
    (htri : 0 < sarea (F.cloud a) (F.cloud b) (F.cloud c))
    (h : ∀ x ∈ ls, InTriangle (F.cloud x) (F.cloud a) (F.cloud b) (F.cloud c)) :
    triangleListCost ls.length ≤ sarea (F.cloud a) (F.cloud b) (F.cloud c) := by
  rcases ls with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨_,_⟩⟩⟩⟩
  · have fl := F.cloud_sub_floor (by decide : 3 ≤ 3) ![a,b,c] check
    have q : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c] := by
      convert fl using 2; funext i; fin_cases i <;> rfl
    have p := ThresholdCosts.triangle_zero q
    rwa [abs_of_pos htri] at p
  · have fl := F.cloud_sub_floor (by decide : 3 ≤ 4) ![a,b,c,u] check
    have q : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud u] := by
      convert fl using 2; funext i; fin_cases i <;> rfl
    have p := ThresholdCosts.triangle_one (Or.inl (h u (by simp))) q
    rwa [abs_of_pos htri] at p
  · have fl := F.cloud_sub_floor (by decide : 3 ≤ 5) ![a,b,c,u,v] check
    have q : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud u,F.cloud v] := by
      convert fl using 2; funext i; fin_cases i <;> rfl
    have p := occupied_two (Or.inl (h u (by simp))) (Or.inl (h v (by simp))) q
    rwa [abs_of_pos htri] at p
  · have fl := F.cloud_sub_floor (by decide : 3 ≤ 6) ![a,b,c,u,v,w] check
    have q : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud u,F.cloud v,F.cloud w] := by
      convert fl using 2; funext i; fin_cases i <;> rfl
    have p := occupied_three (Or.inl (h u (by simp))) (Or.inl (h v (by simp))) (Or.inl (h w (by simp))) q
    rwa [abs_of_pos htri] at p
  · simp at hne
    omega

private theorem triangle_list_le_three (F : Frame) {a b c : ℕ} {ls : List ℕ}
    (hlen : ls.length ≤ 4) (ht : validLabels (a::b::c::ls) = true)
    (hi : ∀ j ∈ ls, InTriangle (F.cloud j) (F.cloud a) (F.cloud b) (F.cloud c)) :
    ls.length ≤ 3 := by
  by_contra! hm
  have hlen : ls.length = 4 := by omega
  rcases ls with _ | ⟨i,_ | ⟨j,_ | ⟨k,_ | ⟨u,_ | ⟨v,vs⟩⟩⟩⟩⟩
  all_goals try simp at hlen
  exact triangle_four_false F (v := ![i,j,k,u]) ht (by
    intro t; apply hi; fin_cases t <;> simp)

theorem support_quad_four (F : Frame) {a b c d : ℕ} {ps : List ℕ}
    (hsize : ps.length = 4) (valid : validLabels (a::b::c::d::ps) = true)
    (hq : ConvexQuad (F.cloud a) (F.cloud b) (F.cloud c) (F.cloud d))
    (hi : ∀ j ∈ ps, InQuad (F.cloud j) (F.cloud a) (F.cloud b) (F.cloud c) (F.cloud d)) :
    (γ+3)*σ ≤ sarea (F.cloud a) (F.cloud b) (F.cloud c) + sarea (F.cloud a) (F.cloud c) (F.cloud d) := by
  classical
  obtain ⟨hl,hn⟩ := validList.mp valid
  let V := F.cloud
  let top (j : ℕ) : Bool := decide (0 < sarea (V a) (V c) (V j))
  let A := ps.filter fun j => !top j
  let B := ps.filter top
  have diag_nonzero (i : ℕ) (hi : i ∈ ps) : sarea (V a) (V c) (V i) ≠ 0 := by
    obtain ⟨hA,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨_,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hC,_⟩ := List.nodup_cons.mp hn
    exact F.cloud_nonzero a c i (hl _ (by simp)) (hl _ (by simp)) (hl _ (by simp [hi]))
      (by intro h; apply hA; simp [h]) (by intro h; apply hC; simp [h,hi])
      (by intro h; apply hA; simp [h,hi])
  have hinA (j : ℕ) (hj : j ∈ A) : InTriangle (V j) (V a) (V b) (V c) := by
    obtain ⟨hm,hsg⟩ := List.mem_filter.mp hj
    have hneg : sarea (V a) (V c) (V j) < 0 := by
      simp [top] at hsg
      exact lt_of_le_of_ne hsg (diag_nonzero _ hm)
    exact ⟨(hi j hm).1,(hi j hm).2.1,by rw [sarea_swap₁₂,neg_pos]; exact hneg⟩
  have hinB (j : ℕ) (hj : j ∈ B) : InTriangle (V j) (V a) (V c) (V d) := by
    obtain ⟨hm,hsg⟩ := List.mem_filter.mp hj
    exact ⟨decide_eq_true_eq.mp hsg,(hi j hm).2.2.1,(hi j hm).2.2.2⟩
  have hsa : (a::b::c::A).Sublist (a::b::c::d::ps) :=
    .cons_cons a (.cons_cons b (.cons_cons c (.cons d List.filter_sublist)))
  have hsb : (a::c::d::B).Sublist (a::b::c::d::ps) :=
    .cons_cons a (.cons b (.cons_cons c (.cons_cons d List.filter_sublist)))
  have va := validList.mpr ⟨fun j hj => hl j (hsa.subset hj),hsa.nodup hn⟩
  have vb := validList.mpr ⟨fun j hj => hl j (hsb.subset hj),hsb.nodup hn⟩
  have la : A.length ≤ 3 := triangle_list_le_three F (List.filter_sublist.length_le.trans hsize.le) va hinA
  have lb : B.length ≤ 3 := triangle_list_le_three F (List.filter_sublist.length_le.trans hsize.le) vb hinB
  have hCa := triangle_list_cost F la va hq.1 hinA
  have hpos : 0 < sarea (V a) (V c) (V d) := by rw [← sarea_cycle]; exact hq.2.2.1
  have hCb := triangle_list_cost F lb vb hpos hinB
  have hL : A.length+B.length = 4 := by
    have e := List.length_eq_length_filter_add (l := ps) top
    change ps.length = B.length+A.length at e
    omega
  interval_cases ea : A.length <;> interval_cases eb : B.length <;>
    norm_num [ea,eb,triangleListCost] at hCa hCb hL <;> linarith only [hCa,hCb]

def quadFourReady (tb : List SFact) (q : Quad) (xs : Fin 4 → ℕ) : Bool :=
  let (a,b,c,d) := q
  validLabels (a::b::c::d::List.ofFn xs) && quadConvexCheck tb q &&
    (List.ofFn xs).all (quadContainsCheck tb q)

theorem quadFourReady_sound (F : Frame) {tb : List SFact} {a b c d : ℕ} {xs : Fin 4 → ℕ}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hc : quadFourReady tb (a,b,c,d) xs = true) :
    (γ+3)*σ ≤ sarea (F.cloud a) (F.cloud b) (F.cloud c) + sarea (F.cloud a) (F.cloud c) (F.cloud d) := by
  simp only [quadFourReady,Bool.and_eq_true,List.all_eq_true] at hc
  exact support_quad_four F (List.length_ofFn) hc.1.1 (quadConvexCheck_sound ht hc.1.2)
    (fun j hj => quadContainsCheck_sound ht (hc.2 j hj))

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
