module

public import Heilbronn.Ten.Corners.U3Geometry
public import Heilbronn.Ten.Corners.U3FourSide.Tables

/-!
# Sorted lower points for the four/zero fan split

Four points on one side of BY are sorted by their distinct horizontal
coordinates. The antichain argument gives their separation and the
two positive pair clearances needed by the printed coefficient rows.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3FourSide

open U3 ThreeCorners Cert Cert.Expr

/-- The four lower labels on the A side, with their coordinates in strictly
increasing horizontal order. -/
theorem exists_ordered {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hc : (lowerA P y).ncard = 4) :
    ∃ g : Fin 4 → Fin 7, (∀ i, g i ∈ lowerA P y) ∧
      StrictMono (fun i => (P (freeIndex (g i))).1) := by
  classical
  let S := (lowerA P y).toFinset
  let pos := fun i : Fin 7 => (P (freeIndex i)).1
  let T := S.image pos
  have hinj : Set.InjOn pos (↑S : Set (Fin 7)) := by
    intro i hi j hj he
    by_contra h
    have hi' : i ∈ lowerA P y := Set.mem_toFinset.mp hi
    have hj' : j ∈ lowerA P y := Set.mem_toFinset.mp hj
    have hg := (ordered_pair_A_side F hi' hj' h he.le).2.2
    change (P (freeIndex i)).1 = (P (freeIndex j)).1 at he
    linarith only [hg, he]
  have hT : T.card = 4 := by
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card']
    exact hc
  have hpre (i : Fin 4) : ∃ j, j ∈ S ∧ pos j = T.orderEmbOfFin hT i :=
    Finset.mem_image.mp (T.orderEmbOfFin_mem hT i)
  choose g hg hpos using hpre
  refine ⟨g, fun i => Set.mem_toFinset.mp (hg i), ?_⟩
  intro i j hij
  change pos (g i) < pos (g j)
  rw [hpos i, hpos j]
  exact (T.orderEmbOfFin hT).strictMono hij

/-- Four lower positions and their increasing horizontal order. -/
def vertices (X : Fin 4 → Point) : Fin 5 → Point :=
  ![(0, 0), X 0, X 1, X 2, X 3]

@[simp]
theorem vertices_succ (X : Fin 4 → Point) (i : Fin 4) :
    vertices X i.succ = X i := by
  fin_cases i <;> rfl

/-- The eight coordinates, with the ordinates rescaled by the strip height. -/
def unitCoordinates (X : Fin 4 → Point) (j : ℕ) : ℝ :=
  match j with
  | 0 => (X 0).1
  | 1 => (X 0).2 / (31 / 100)
  | 2 => (X 1).1
  | 3 => (X 1).2 / (31 / 100)
  | 4 => (X 2).1
  | 5 => (X 2).2 / (31 / 100)
  | 6 => (X 3).1
  | 7 => (X 3).2 / (31 / 100)
  | _ => 0

/-- On a valid label, the point expression evaluates to the corresponding vertex. -/
theorem eval_point (X : Fin 4 → Point) (j : Fin 5) :
    ((point j.val).1.eval (unitCoordinates X), (point j.val).2.eval (unitCoordinates X)) = vertices X j := by
  fin_cases j <;> ext <;> simp [point, unitCoordinates, stripHeight, vertices] <;> ring

/-- A triangle factor, recovered from its actual vertices. -/
theorem eval_triFactor (X : Fin 4 → Point) (i j k : Fin 5) :
    (triFactor i.val j.val k.val).eval (unitCoordinates X) =
      sarea (vertices X i) (vertices X j) (vertices X k) - 93 / 1000 := by
  rw [triFactor, eval_minus, eval_esarea, eval_point, eval_point, eval_point]
  norm_num [threshold]

private theorem bounds (X : Fin 4 → Point)
    (hh : ∀ i, 0 ≤ (X i).1 ∧ (X i).1 ≤ 1 ∧ 0 ≤ (X i).2 ∧ (X i).2 ≤ 31 / 100) :
    ∀ j, 0 ≤ unitCoordinates X j ∧ unitCoordinates X j ≤ 1 := by
  intro j
  rcases lt_or_ge j 8 with hj | hj
  · interval_cases j <;> simp [unitCoordinates] <;>
      have h0 := hh 0 <;> have h1 := hh 1 <;> have h2 := hh 2 <;> have h3 := hh 3 <;>
      constructor <;> linarith [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.1, h1.2.1, h1.2.2.1,
        h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm]
    norm_num [unitCoordinates]

/-- The four ordered actual lower points satisfy all strip and pair factors in
the certificate rows. -/
theorem frame_of_ordered {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (g : Fin 4 → Fin 7) (hg : ∀ i, g i ∈ lowerA P y)
    (hord : StrictMono fun i => (P (freeIndex (g i))).1) :
    Frame (unitCoordinates fun i => P (freeIndex (g i))) := by
  let X := fun i : Fin 4 => P (freeIndex (g i))
  have hx (i : Fin 4) : 0 ≤ (X i).1 ∧ (X i).1 ≤ 1 ∧ 0 ≤ (X i).2 ∧ (X i).2 ≤ 31 / 100 := by
    obtain ⟨h0, h1, h2, -⟩ := F.square (freeIndex (g i))
    have h := lower_height_of_A_side F (hg i)
    unfold lowerAreaFloor at h
    have hs : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact ⟨h0, h1, h2, by linarith only [h, hs]⟩
  have hclear (i : Fin 4) : 93 / 1000 ≤ (X i).1 ∧ 93 / 1000 ≤ (X i).1 - (X i).2 :=
    lower_clearances F (hg i).1
  have hpair (i j : Fin 4) (hij : i < j) :
      93 / 1000 ≤ sarea (0, 1) (X i) (X j) ∧ 93 / 1000 ≤ sarea (1, 1) (X i) (X j) ∧
      93 / 1000 ≤ (X j).1 - (X i).1 := by
    have ne : g i ≠ g j := by
      intro h
      have hl := hord hij
      change (P (freeIndex (g i))).1 < (P (freeIndex (g j))).1 at hl
      rw [h] at hl
      exact lt_irrefl _ hl
    have h := ordered_pair_A_side F (hg i) (hg j) ne (hord hij).le
    rw [F.anchorB, F.anchorC] at h
    exact h
  refine ⟨bounds X hx, ?_, ?_, ?_⟩
  · intro i hi
    have q0 := hx 0
    have q1 := hx 1
    have q2 := hx 2
    have q3 := hx 3
    have c0 := hclear 0
    have c1 := hclear 1
    have c2 := hclear 2
    have c3 := hclear 3
    have d1 := (hpair 0 1 (by decide)).2.2
    have d2 := (hpair 1 2 (by decide)).2.2
    have d3 := (hpair 2 3 (by decide)).2.2
    interval_cases i <;>
      norm_num [affineFactor, point, unitCoordinates, stripHeight, threshold] <;>
      linarith [q0.2.1, q0.2.2.1, q0.2.2.2, q1.2.1, q1.2.2.1, q1.2.2.2,
        q2.2.1, q2.2.2.1, q2.2.2.2, q3.2.1, q3.2.2.1, q3.2.2.2,
        c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  · intro i j hi hij hj
    let a : Fin 5 := ⟨i, by omega⟩
    let b : Fin 5 := ⟨j, by omega⟩
    let a' : Fin 4 := ⟨i - 1, by omega⟩
    let b' : Fin 4 := ⟨j - 1, by omega⟩
    have hnum : a' < b' := by change i - 1 < j - 1; omega
    have ea : vertices X a = X a' := by
      have eq : a = a'.succ := Fin.ext (by change i = i - 1 + 1; omega)
      rw [eq, vertices_succ]
    have eb : vertices X b = X b' := by
      have eq : b = b'.succ := Fin.ext (by change j = j - 1 + 1; omega)
      rw [eq, vertices_succ]
    have ha := eval_point X a
    have hb := eval_point X b
    change 0 ≤ (bFactor i j).eval (unitCoordinates X)
    rw [bFactor, eval_minus, eval_esarea, show i = a.val from rfl, show j = b.val from rfl, ha, hb, ea, eb]
    norm_num [threshold]
    linarith only [(hpair a' b' hnum).1]
  · intro i j hi hij hj
    let a : Fin 5 := ⟨i, by omega⟩
    let b : Fin 5 := ⟨j, by omega⟩
    let a' : Fin 4 := ⟨i - 1, by omega⟩
    let b' : Fin 4 := ⟨j - 1, by omega⟩
    have hnum : a' < b' := by change i - 1 < j - 1; omega
    have ea : vertices X a = X a' := by
      have eq : a = a'.succ := Fin.ext (by change i = i - 1 + 1; omega)
      rw [eq, vertices_succ]
    have eb : vertices X b = X b' := by
      have eq : b = b'.succ := Fin.ext (by change j = j - 1 + 1; omega)
      rw [eq, vertices_succ]
    have ha := eval_point X a
    have hb := eval_point X b
    change 0 ≤ (cFactor i j).eval (unitCoordinates X)
    rw [cFactor, eval_minus, eval_esarea, show i = a.val from rfl, show j = b.val from rfl, ha, hb, ea, eb]
    norm_num [threshold]
    linarith only [(hpair a' b' hnum).2.1]

/-- The vertices in the order specified by a list of labels. -/
def cyclicVertices (order : List ℕ) (X : Fin 4 → Point) (i : Fin 5) : Point :=
  let j := (order[i.val]?).getD 0
  vertices X ⟨j % 5, Nat.mod_lt _ (by decide)⟩

private theorem triangle_positive_of_order (order : List ℕ) (X : Fin 4 → Point)
    (hlength : order.length = 5) (hsmall : ∀ a ∈ order, a < 5)
    (hconvex : IsConvexPolygon (cyclicVertices order X))
    (harea : 93 / 2000 ≤ minTriangleArea (vertices X)) :
    ∀ i j k, Follows order i j k → 0 ≤ (triFactor i j k).eval (unitCoordinates X) := by
  intro i j k hf
  obtain ⟨hi, hj, hk, h₁, h₂⟩ := hf
  let a : Fin 5 := ⟨order.idxOf i, hlength ▸ List.idxOf_lt_length_of_mem hi⟩
  let b : Fin 5 := ⟨order.idxOf j, hlength ▸ List.idxOf_lt_length_of_mem hj⟩
  let c : Fin 5 := ⟨order.idxOf k, hlength ▸ List.idxOf_lt_length_of_mem hk⟩
  let i' : Fin 5 := ⟨i, hsmall i hi⟩
  let j' : Fin 5 := ⟨j, hsmall j hj⟩
  let k' : Fin 5 := ⟨k, hsmall k hk⟩
  have orderCases : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    change 0 < (b.val + 5 - a.val) % 5 at h₁
    change (b.val + 5 - a.val) % 5 < (c.val + 5 - a.val) % 5 at h₂
    simp only [Fin.lt_def]
    omega
  have er (n : ℕ) (hn : n ∈ order) :
      cyclicVertices order X ⟨order.idxOf n, hlength ▸ List.idxOf_lt_length_of_mem hn⟩ =
        vertices X ⟨n, hsmall n hn⟩ := by
    simp [cyclicVertices, List.getElem?_idxOf hn, Nat.mod_eq_of_lt (hsmall n hn)]
  have hpos : 0 < sarea (vertices X i') (vertices X j') (vertices X k') := by
    rw [← er i hi, ← er j hj, ← er k hk]
    rcases orderCases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hconvex a b c h₁ h₂
    · rw [← sarea_cycle]
      exact hconvex b c a h₁ h₂
    · rw [sarea_cycle]
      exact hconvex c a b h₁ h₂
  have hne (u v w : Fin 5) (hs : 0 < sarea (vertices X u) (vertices X v) (vertices X w)) :
      u ≠ v ∧ v ≠ w ∧ u ≠ w := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [sarea_self₁₂] at hs
      exact (lt_irrefl 0 hs).elim
    · rintro rfl
      rw [sarea_self₂₃] at hs
      exact (lt_irrefl 0 hs).elim
    · rintro rfl
      rw [sarea_self₁₃] at hs
      exact (lt_irrefl 0 hs).elim
  obtain ⟨hij, hjk, hik⟩ := hne i' j' k' hpos
  have h := sarea_ge_of_le_min_of_pos (by norm_num) harea i' j' k' hpos hij hjk hik
  rw [show i = i'.val from rfl, show j = j'.val from rfl, show k = k'.val from rfl, eval_triFactor]
  linarith only [h]

/-- The six orders with intermediate lower points on both chains between A
and the rightmost lower point. -/
def checkedOrders : Fin 6 → List ℕ :=
  ![[0, 2, 3, 4, 1], [0, 1, 3, 4, 2], [0, 1, 2, 4, 3],
    [0, 3, 4, 2, 1], [0, 2, 4, 3, 1], [0, 1, 4, 3, 2]]

/-- Each of the six split pentagon orders contradicts the strip clearances
and the doubled area bound. -/
theorem checked_order_false (X : Fin 4 → Point) (i : Fin 6)
    (frame : Frame (unitCoordinates X))
    (hconvex : IsConvexPolygon (cyclicVertices (checkedOrders i) X))
    (harea : 93 / 2000 ≤ minTriangleArea (vertices X)) : False := by
  have len : (checkedOrders i).length = 5 := by fin_cases i <;> rfl
  have small : ∀ j ∈ checkedOrders i, j < 5 := by
    fin_cases i <;> intro j hj <;> simp [checkedOrders] at hj <;>
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  have positive := triangle_positive_of_order _ X len small hconvex harea
  fin_cases i
  · exact excludes_order1 _ frame positive
  · exact excludes_order2 _ frame positive
  · exact excludes_order3 _ frame positive
  · exact excludes_order4 _ frame positive
  · exact excludes_order5 _ frame positive
  · exact excludes_order6 _ frame positive

/-- The five sorted positions inherit the minimum-area bound. -/
theorem ordered_min_area {P : Fin 10 → Point} {x y z : Fin 7}
    (F : FanGeometry P x y z) (g : Fin 4 → Fin 7)
    (hord : StrictMono fun i => (P (freeIndex (g i))).1) :
    93 / 2000 ≤ minTriangleArea (vertices fun q => P (freeIndex (g q))) := by
  let X (q : Fin 4) := P (freeIndex (g q))
  have hinjG : Function.Injective g := by
    intro i j e
    exact hord.injective (by show (X i).1 = (X j).1; unfold X; rw [e])
  have hfin : Function.Injective freeIndex := Fin.natAdd_injective 7 3
  have hn (i : Fin 4) : (0 : Fin 10) ≠ freeIndex (g i) := by
    intro e
    have h := congrArg Fin.val e
    change 0 = 3 + (g i).val at h
    omega
  have hinj : Function.Injective ![(0 : Fin 10), freeIndex (g 0), freeIndex (g 1),
      freeIndex (g 2), freeIndex (g 3)] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hfin.eq_iff, hinjG.eq_iff, hn]
  exact
    min_sub F.floor _ ![0, freeIndex (g 0), freeIndex (g 1), freeIndex (g 2), freeIndex (g 3)]
      (by decide) hinj (fun i => by
        fin_cases i
        · exact F.anchorA.symm
        · rfl
        · rfl
        · rfl
        · rfl)

/-- If the four actual lower points and A have one of the six split pentagon
orders, the coefficient rows exclude the configuration. -/
theorem actual_checked_order_false {P : Fin 10 → Point} {x y z : Fin 7}
    (F : FanGeometry P x y z) (g : Fin 4 → Fin 7) (hg : ∀ i, g i ∈ lowerA P y)
    (hord : StrictMono fun i => (P (freeIndex (g i))).1) (i : Fin 6)
    (hconvex : IsConvexPolygon
      (cyclicVertices (checkedOrders i) (fun q => P (freeIndex (g q))))) : False := by
  exact checked_order_false _ i (frame_of_ordered F g hg hord) hconvex (ordered_min_area F g hord)

end Heilbronn.Ten.Corners.U3FourSide
