module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportInference
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.MetricGeometry

/-! The line through two actual points and its crossing edges. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

inductive LineHull
  | central
  | anchors

def LineHull.size : LineHull → ℕ
  | .central => 3
  | .anchors => 6

def LineHull.vertex : (h : LineHull) → Fin h.size → ℕ
  | .central => ![0,2,5]
  | .anchors => Fin.val

def LineHull.polygon : LineHull → Polygon
  | .central => .triangle (0,2,5) true
  | .anchors => .hexagon

theorem LineHull.vertices_eq (h : LineHull) : h.polygon.vertices = List.ofFn h.vertex := by
  cases h <;> decide +kernel

def lineCode {n : ℕ} (c : Fin (2^n)) : Fin n → Bool :=
  fun i => c.val.testBit i.val

theorem lineCode_surjective {n : ℕ} (w : Fin n → Bool) : ∃ c, lineCode c = w := by
  let bs := List.ofFn w
  let bits := BitVec.ofBoolListLE bs
  refine ⟨⟨bits.toNat, by simpa [bs] using bits.isLt⟩, funext fun i => ?_⟩
  change bits.getLsbD i.val = w i
  dsimp only [bits]
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [bs, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]

set_option maxSynthPendingDepth 16 in
def wordLegal {n : ℕ} (w : Fin n → Bool) : Bool :=
  decide ((∃ i, w i = true) ∧ (∃ i, w i = false) ∧
    ∀ i j k l, i < j → j < k → k < l → w i = w k → w j = w l → w i = w j)

theorem notAlternating {A B C D O Q : Point}
    (a : 0 < sarea A B C) (b : 0 < sarea A B D)
    (c : 0 < sarea A C D) (d : 0 < sarea B C D)
    (p : 0 < sarea O Q A) (q : sarea O Q B ≤ 0)
    (r : 0 < sarea O Q C) (s : sarea O Q D ≤ 0) : False := by
  have h :
      sarea B C D * sarea O Q A - sarea A C D * sarea O Q B +
      sarea A B D * sarea O Q C - sarea A B C * sarea O Q D = 0 := by
    unfold sarea
    ring
  linarith only [h,mul_pos d p,mul_nonpos_of_nonneg_of_nonpos c.le q,
    mul_pos b r,mul_nonpos_of_nonneg_of_nonpos a.le s]

theorem sarea_pos_of_hull {A B X : Point} {S : Set Point}
    (hX : X ∈ convexHull ℝ S) (hS : ∀ Y ∈ S, 0 < sarea A B Y) :
    0 < sarea A B X := by
  have hcvx : Convex ℝ {Y : Point | 0 < sarea A B Y} := by
    intro Y hY Z hZ u v hu hv huv
    change 0 < sarea A B Y at hY
    change 0 < sarea A B Z at hZ
    change 0 < sarea A B (u • Y + v • Z)
    have h : sarea A B (u • Y + v • Z) = u * sarea A B Y + v * sarea A B Z := by
      simp only [sarea, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((B.1 - A.1) * A.2 - (B.2 - A.2) * A.1) * huv
    rw [h]
    rcases hu.eq_or_lt with e | u0
    · rw [←e,zero_mul,zero_add]
      have v0 : 0 < v := by linarith only [e,huv]
      exact mul_pos v0 hZ
    · exact add_pos_of_pos_of_nonneg (mul_pos u0 hY) (mul_nonneg hv hZ.le)
  have hsub : S ⊆ {Y : Point | 0 < sarea A B Y} := fun Y hY => hS Y hY
  exact convexHull_min hsub hcvx hX

theorem LineHull.convex {F : Frame} {tb : List SFact} {L : LineHull} {u : ℕ}
    (ht : AllHold (SFact.Holds F.cloud) tb) (h : L.polygon.contains tb u = true) :
    IsConvexPolygon (F.cloud ∘ L.vertex) := by
  intro i j k hij hjk
  cases L
  · have all : ∀ i j k : Fin 3, i < j → j < k → i = 0 ∧ j = 1 ∧ k = 2 := by decide +kernel
    have e := all i j k hij hjk
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact F.d_b_c_pos
  · have h' : ∀ t ∈ hexTriples, hasSign tb t true = true :=
      List.all_eq_true.mp ((show _ && _ = true from h) |> fun z => (Bool.and_eq_true_iff.mp z).1)
    have all : ∀ i j k : Fin 6, i < j → j < k → (i.val,j.val,k.val) ∈ hexTriples := by decide +kernel
    exact hasSign_sound ht (h' _ (all i j k hij hjk))

theorem polygon_line_word {n : ℕ} {V : Fin n → Point} {O Q : Point}
    (cv : IsConvexPolygon V) (hc : O ∈ convexHull ℝ (Set.range V))
    (nz : ∀ i, sarea O Q (V i) ≠ 0) :
    ∃ c : Fin (2^n), wordLegal (lineCode c) = true ∧
      ∀ i, OrientHolds (lineCode c i) (sarea O Q (V i)) := by
  classical
  let w (i : Fin n) := decide (0 < sarea O Q (V i))
  have related (i) : OrientHolds (w i) (sarea O Q (V i)) := by
    by_cases hc : 0 < sarea O Q (V i)
    · simp [w,hc,OrientHolds]
    · simpa [w,hc,OrientHolds] using lt_of_le_of_ne (le_of_not_gt hc) (nz i)
  have hwPos (i : Fin n) (h : w i = true) : 0 < sarea O Q (V i) := by
    simpa [h,OrientHolds] using related i
  have hwNeg (i : Fin n) (h : w i = false) : sarea O Q (V i) < 0 := by
    simpa [h,OrientHolds] using related i
  obtain ⟨c,eq⟩ := lineCode_surjective w
  refine ⟨c,?_,?_⟩
  swap
  · rw [eq]
    exact related
  rw [eq,wordLegal]
  apply decide_eq_true_eq.mpr
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    have h := sarea_pos_of_hull (A := Q) (B := O) hc (by
      rintro _ ⟨i,rfl⟩
      rw [sarea_swap₁₂]
      exact neg_pos.mpr (hwNeg i (Bool.eq_false_iff.mpr (hn i))))
    rw [sarea_self₂₃] at h
    exact h.false
  · by_contra! hn
    have h := sarea_pos_of_hull (A := O) (B := Q) hc (by
      rintro _ ⟨i,rfl⟩
      exact hwPos i (by cases e : w i; exact (hn i e).elim; rfl))
    rw [sarea_self₁₃] at h
    exact h.false
  · intro i j k l hij hjk hkl hik hjl
    have a := cv i j k hij hjk
    have b := cv i j l hij (hjk.trans hkl)
    have c := cv i k l (hij.trans hjk) hkl
    have d := cv j k l hjk hkl
    cases ei : w i <;> cases ej : w j
    · rfl
    · exfalso
      have ha := hwNeg i ei
      have hb := hwPos j ej
      have hc := hwNeg k (hik.symm.trans ei)
      have hd := hwPos l (hjl.symm.trans ej)
      exact notAlternating a b c d (by rw [sarea_swap₁₂]; exact neg_pos.mpr ha)
        (by rw [sarea_swap₁₂]; exact neg_nonpos.mpr hb.le)
        (by rw [sarea_swap₁₂]; exact neg_pos.mpr hc)
        (by rw [sarea_swap₁₂]; exact neg_nonpos.mpr hd.le)
    · exact (notAlternating a b c d (hwPos i ei) (hwNeg j ej).le
        (hwPos k (hik.symm.trans ei)) (hwNeg l (hjl.symm.trans ej)).le).elim
    · rfl

def lineReady (L : LineHull) (tb : List SFact) (u v : ℕ) : Bool :=
  validLabels (u::v::L.polygon.vertices) && L.polygon.contains tb u && L.polygon.contains tb v

def lineCompatible (L : LineHull) (tb : List SFact) (u v : ℕ)
    (c : Fin (2^L.size)) : Bool :=
  wordLegal (lineCode c) && (List.finRange L.size).all fun i =>
    match Bracket.read (L.vertex i,u,v) tb with
    | none => true
    | some b => b == lineCode c i

theorem line_candidates (F : Frame) {L : LineHull} {tb : List SFact} {u v : ℕ}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hr : lineReady L tb u v = true) :
    ∃ c : Fin (2^L.size), lineCompatible L tb u v c = true ∧
      ∀ i, OrientHolds (lineCode c i) (Bracket.eval F.cloud (L.vertex i,u,v)) := by
  simp only [lineReady,Bool.and_eq_true] at hr
  have hc := L.convex ht hr.1.2
  have hP := Polygon.contains_sound ht hr.1.2
  have hHull : F.cloud u ∈ convexHull ℝ (Set.range (F.cloud ∘ L.vertex)) := by
    apply convexHull_mono _ hP
    rintro _ ⟨i,hi,rfl⟩
    rw [L.vertices_eq] at hi
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
    exact ⟨k,rfl⟩
  have nz (i : Fin L.size) : sarea (F.cloud u) (F.cloud v) (F.cloud (L.vertex i)) ≠ 0 := by
    have h := hr.1.1
    have hm : L.vertex i ∈ L.polygon.vertices := by rw [L.vertices_eq]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    simp only [validLabels,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.nodup_cons] at h
    have iv : L.vertex i ≠ v := fun e => h.2.2.1 (e ▸ hm)
    have iu : L.vertex i ≠ u := fun e => h.2.1 (List.mem_cons_of_mem _ (e ▸ hm))
    have uv : u ≠ v := fun e => h.2.1 (e ▸ List.mem_cons_self)
    exact F.cloud_nonzero u v (L.vertex i) (h.1 u (by simp)) (h.1 v (by simp))
      (h.1 _ (by simp [hm])) uv (Ne.symm iv) (Ne.symm iu)
  obtain ⟨c,hc',ho⟩ := polygon_line_word hc hHull nz
  have orient (i) : OrientHolds (lineCode c i) (Bracket.eval F.cloud (L.vertex i,u,v)) := by
    unfold Bracket.eval
    rw [← sarea_cycle (F.cloud (L.vertex i)) (F.cloud u) (F.cloud v)]
    exact ho i
  refine ⟨c,?_,orient⟩
  simp only [lineCompatible,Bool.and_eq_true,List.all_eq_true]
  refine ⟨hc',fun i _ => ?_⟩
  cases eq : Bracket.read (L.vertex i,u,v) tb with
  | none => rfl
  | some b =>
    have z := Bracket.read_sound ht eq
    apply beq_iff_eq.mpr
    cases e : lineCode c i <;> cases b
    · rfl
    · have q := orient i
      rw [e] at q
      exact (q.not_gt z).elim
    · have q := orient i
      rw [e] at q
      exact (z.not_gt q).elim
    · rfl

def lineInfer (L : LineHull) (tb : List SFact) (u v : ℕ) (i : Fin L.size) (sg : Bool) : Bool :=
  lineReady L tb u v && (List.finRange (2^L.size)).all fun c =>
    !lineCompatible L tb u v c || lineCode c i == sg

theorem lineInfer_sound (F : Frame) {tb : List SFact} {L : LineHull} {u v : ℕ} {i : Fin L.size} {sg : Bool}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hg : lineInfer L tb u v i sg = true) :
    SFact.Holds F.cloud (Bracket.fact (L.vertex i,u,v) sg) := by
  simp only [lineInfer,Bool.and_eq_true,List.all_eq_true] at hg
  obtain ⟨c,haveC,hs⟩ := line_candidates F ht hg.1
  have q := hg.2 c (List.mem_finRange _)
  simp only [haveC,Bool.not_true,Bool.false_or,beq_iff_eq] at q
  exact Bracket.fact_intro _ _ (q ▸ hs i)

def chordCheck (tb : List SFact) (u v : ℕ) (crossing : Quad) (e : ℕ × ℕ) (useSecond : Bool) : Bool :=
  let (a,b,c,d) := crossing
  let (i,j) := e
  let x := if useSecond then v else u
  validLabels [i,j,x] &&
    hasSign tb (a,b,u) true && hasSign tb (c,d,v) true &&
    hasSign tb (u,v,a) true && hasSign tb (u,v,b) false &&
    hasSign tb (u,v,c) false && hasSign tb (u,v,d) true &&
    [a,b,c,d].all (fun w => w == i || w == j || hasSign tb (i,j,w) true)

theorem chordCheck_sound (F : Frame) {tb : List SFact} {u v : ℕ} {crossing : Quad} {e : ℕ × ℕ}
    {useSecond : Bool} (ht : AllHold (SFact.Holds F.cloud) tb)
    (hc : chordCheck tb u v crossing e useSecond = true) :
    SFact.Holds F.cloud (Bracket.fact (e.1,e.2,if useSecond then v else u) true) := by
  rcases crossing with ⟨a,b,c,d⟩
  rcases e with ⟨i,j⟩
  let x := if useSecond then v else u
  have check :
      validLabels [i,j,x] = true ∧ hasSign tb (a,b,u) true = true ∧ hasSign tb (c,d,v) true = true ∧
      hasSign tb (u,v,a) true = true ∧ hasSign tb (u,v,b) false = true ∧
      hasSign tb (u,v,c) false = true ∧ hasSign tb (u,v,d) true = true ∧
      ∀ w ∈ [a,b,c,d], (w == i || w == j || hasSign tb (i,j,w) true) = true := by
    simpa [chordCheck,Bool.and_eq_true,List.all_eq_true,and_assoc,x] using hc
  obtain ⟨ok,abu,cdv,pa,nb,nc,pd,h⟩ := check
  let hull : Set Point := {p | ∃ k ∈ [a,b,c,d], F.cloud k = p}
  have sides : F.cloud u ∈ convexHull ℝ hull ∧ F.cloud v ∈ convexHull ℝ hull :=
    EightBoundary.cap_contains_of_crossing_edges
      ⟨a,by simp,rfl⟩ ⟨b,by simp,rfl⟩ ⟨c,by simp,rfl⟩ ⟨d,by simp,rfl⟩
      (hasSign_sound ht abu) (hasSign_sound ht cdv)
      (hasSign_sound ht pa) (hasSign_sound ht nb) (hasSign_sound ht nc) (hasSign_sound ht pd)
  have incl : F.cloud x ∈ convexHull ℝ hull := by
    cases useSecond
    · exact sides.1
    · exact sides.2
  have hn : 0 ≤ sarea (F.cloud i) (F.cloud j) (F.cloud x) := by
    apply EightBoundary.sarea_nonneg_of_hull incl
    intro w hw
    obtain ⟨k,hk,rfl⟩ := hw
    have s := h k hk
    simp only [Bool.or_eq_true,beq_iff_eq] at s
    rcases s with (rfl | rfl) | hs
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact (hasSign_sound ht hs).le
  exact Bracket.fact_intro _ true (lt_of_le_of_ne hn (bracket_nonzero F (t := (i,j,x)) ok).symm)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
