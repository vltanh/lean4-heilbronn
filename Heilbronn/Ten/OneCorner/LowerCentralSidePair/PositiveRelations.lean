module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Relations

/-! Geometric soundness of the inequality operands in the scalar tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Nine.SixBoundary (transpose sarea_transpose)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (positiveOrder meshOK)
open Pentagon (triangleInside triangleInside_sound hasSign hasSign_sound labelsOK labelsOK_sound
  atLabels areaQuadOK quadConvex_sound quadInside_sound mesh_bounds quadCost)
open Cover SignTrace IntervalCertificate

def orientedPoint (sg : Bool) (U : Point) : Point :=
  if sg then U else transpose U

theorem orientedPoint_area (sg : Bool) (A B C : Point) :
    sarea (orientedPoint sg A) (orientedPoint sg B) (orientedPoint sg C) =
      sgArea sg (sarea A B C) := by
  cases sg <;> simp [orientedPoint,sgArea,sarea_transpose]

private theorem orientedPoint_min {n : ℕ} (sg : Bool) (P : Fin n → Point) :
    minTriangleArea (orientedPoint sg ∘ P) = minTriangleArea P := by
  cases sg
  · have he : orientedPoint false = affineMap 0 1 1 0 0 0 := by
      funext p
      simp [orientedPoint,transpose,affineMap]
    rw [he,minTriangleArea_affineMap]
    norm_num
  · rfl

private theorem orientedPoint_sg (sg : Bool) (v : ℝ) :
    sgArea sg v = (polarity sg : ℝ)*v := by
  cases sg <;> norm_num [sgArea,polarity]

section
variable {V : ℕ → Point}

private theorem known_pos {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {sg : Bool} {a b c : ℕ} (hc : hasSign tb (a,b,c) sg = true) :
    0 < sarea (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V c)) := by
  rw [orientedPoint_area]
  change 0 < sgArea sg (Bracket.eval V (a,b,c))
  rw [sgArea_eq_abs (hasSign_sound ht hc)]
  exact abs_pos.mpr (orient_ne_zero (hasSign_sound ht hc))

theorem Domain.pentagon_support (S : Domain V) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c d e : ℕ} {sg : Bool}
    (hL : labelsOK [a,b,c,d,e] = true) (hP : polygon5OK tb (a,b,c,d,e) sg = true) :
    (11*(93/1000)) * (sgArea sg (sarea (V a) (V b) (V e))-sgArea sg (sarea (V a) (V b) (V d))) ≤
      sgArea sg (sarea (V a) (V b) (V e))*sgArea sg (sarea (V a) (V d) (V e)) := by
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hm := S.selection [a,b,c,d,e] (by simp) hLt hnd
  have he : atLabels V [a,b,c,d,e] = ![V a,V b,V c,V d,V e] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  let W : Fin 5 → Point := ![orientedPoint sg (V a),orientedPoint sg (V b),orientedPoint sg (V c),
    orientedPoint sg (V d),orientedPoint sg (V e)]
  have he' : W = orientedPoint sg ∘ ![V a,V b,V c,V d,V e] := by
    funext i
    fin_cases i <;> rfl
  have hm' : (93/1000 : ℝ)/2 ≤ minTriangleArea W := by
    rw [he',orientedPoint_min]
    linarith only [hm]
  simp only [polygon5OK,List.all_eq_true] at hP
  have hc : IsConvexPolygon W := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      first
      | exact False.elim (by revert hij hjk; decide)
      | exact known_pos ht (hP _ (by simp))
  have h := PentagonSupport.product_bound (by norm_num) hc hm'
  change 11*(93/1000) * (sarea (W 0) (W 1) (W 4)-sarea (W 0) (W 1) (W 3)) ≤
    sarea (W 0) (W 1) (W 4)*sarea (W 0) (W 3) (W 4) at h
  simpa [W,orientedPoint_area] using h

theorem quad_holds {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c d : ℕ} {ps : List ℕ} {sg : Bool} (hc : areaQuadOK tb (a,b,c,d) sg ps = true) :
    labelsOK (a::b::c::d::ps) = true ∧
      ConvexQuad (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V c)) (orientedPoint sg (V d)) ∧
      ∀ i ∈ ps, InQuad (orientedPoint sg (V i)) (orientedPoint sg (V a)) (orientedPoint sg (V b))
        (orientedPoint sg (V c)) (orientedPoint sg (V d)) := by
  cases sg
  · simp only [areaQuadOK,Bool.false_eq_true,ite_false,Bool.and_eq_true,List.all_eq_true] at hc
    have mq := quadConvex_sound ht hc.1.2
    have hL : labelsOK (a::b::c::d::ps) = true := by
      obtain ⟨hLt,hnd⟩ := labelsOK_sound hc.1.1.1
      simp only [labelsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      have he : List.Perm (a::d::c::b::ps) (a::b::c::d::ps) := by
        apply List.Perm.cons
        exact (List.Perm.swap ..).trans ((List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..))
      exact ⟨fun i hi => hLt i (he.mem_iff.mpr hi),he.nodup_iff.mp hnd⟩
    refine ⟨hL,?_,?_⟩
    · simp only [ConvexQuad,orientedPoint_area,sgArea,Bool.false_eq_true,ite_false,neg_pos]
      obtain ⟨m₁,m₂,m₃,m₄⟩ := mq
      unfold sarea at *
      exact ⟨by linarith only [m₃],by linarith only [m₂],by linarith only [m₁],by linarith only [m₄]⟩
    · intro i hi
      have ⟨m₁,m₂,m₃,m₄⟩ := quadInside_sound ht (hc.2 i hi)
      simp only [InQuad,orientedPoint_area,sgArea,Bool.false_eq_true,ite_false,neg_pos]
      exact ⟨by rwa [sarea_swap₁₂ (V b) (V a),neg_lt_zero],by rwa [sarea_swap₁₂ (V c) (V b),neg_lt_zero],
        by rwa [sarea_swap₁₂ (V d) (V c),neg_lt_zero],by rwa [sarea_swap₁₂ (V a) (V d),neg_lt_zero]⟩
  · simp only [areaQuadOK,ite_true,Bool.and_eq_true,List.all_eq_true] at hc
    exact ⟨hc.1.1.1,quadConvex_sound ht hc.1.2,fun i hi => quadInside_sound ht (hc.2 i hi)⟩

private theorem oriented_triangle {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c i : ℕ} {sg : Bool} (hc : triangleInside tb (a,b,c) sg i = true) :
    InTriangle (orientedPoint sg (V i)) (orientedPoint sg (V a)) (orientedPoint sg (V b)) (orientedPoint sg (V c)) := by
  simp only [triangleInside,Bool.and_eq_true] at hc
  exact ⟨known_pos ht hc.1.1,known_pos ht hc.1.2,known_pos ht hc.2⟩

theorem Domain.quad_support (S : Domain V) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c d : ℕ} {ps : List ℕ} {sg : Bool} {i : Fin 3}
    (hc : (Relation.supportQuad (a,b,c,d) ps sg i).premise tb = true) :
    (supportRate i : ℝ)*(93/1000)*(sgArea sg (sarea (V a) (V b) (V d))-sgArea sg (sarea (V a) (V c) (V d))) ≤
      sgArea sg (sarea (V a) (V b) (V c))*sgArea sg (sarea (V a) (V b) (V d)) := by
  simp only [Relation.premise,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hc,hlen⟩,hproof⟩ := hc
  obtain ⟨hL,hQ,hps⟩ := quad_holds ht hc
  have hp : List.Perm (a::b::c::d::ps) (a::b::d::c::ps) :=
    List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap ..))
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hL
  have hm := S.selection (a::b::d::c::ps) (by simp) (fun j hj => hLt j (hp.mem_iff.mpr hj)) (hp.nodup_iff.mp hnd)
  let M := orientedPoint sg ∘ V
  suffices hgo : (supportRate i : ℝ)*(93/1000)*(sarea (M a) (M b) (M d)-sarea (M a) (M c) (M d)) ≤
      sarea (M a) (M b) (M c)*sarea (M a) (M b) (M d) by
    simpa [M,orientedPoint_area] using hgo
  have h := (orientedPoint_min sg (atLabels V (a::b::d::c::ps))).symm ▸ hm
  fin_cases i
  · simp at hlen
    rcases ps with _ | ⟨p,_ | ⟨q,qs⟩⟩ <;> try simp at hlen
    have e : orientedPoint sg ∘ atLabels V [a,b,d,c,p] = ![M a,M b,M d,M c,M p] := by
      funext j
      fin_cases j <;> rfl
    rw [e] at h
    have hx := QuadrilateralSupport.one_support (s := (93/1000 : ℝ)) (by norm_num) hQ
      (hps p (by simp)) (by norm_num; exact h)
    norm_num [supportRate] at hx ⊢
    exact hx
  · simp at hlen
    rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,rs⟩⟩⟩ <;> try simp at hlen
    have e : orientedPoint sg ∘ atLabels V [a,b,d,c,p,q] = ![M a,M b,M d,M c,M p,M q] := by
      funext j
      fin_cases j <;> rfl
    rw [e] at h
    have hx := QuadrilateralSupport.two_support_refined (s := (93/1000 : ℝ)) (by norm_num) hQ
      (hps p (by simp)) (hps q (by simp)) (by norm_num; exact h)
    norm_num [supportRate] at hx ⊢
    exact hx
  · simp at hlen
    rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,rs⟩⟩⟩ <;> try simp at hlen
    have e : orientedPoint sg ∘ atLabels V [a,b,d,c,p,q] = ![M a,M b,M d,M c,M p,M q] := by
      funext j
      fin_cases j <;> rfl
    rw [e] at h
    norm_num [Fin.ext_iff,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hproof
    have hx := QuadrilateralSupport.two_central_support (s := (93/1000 : ℝ)) (by norm_num) hQ
      (hps p (by simp)) (hps q (by simp))
      (oriented_triangle ht hproof.1.1) (oriented_triangle ht hproof.1.2)
      (oriented_triangle ht hproof.2.1) (oriented_triangle ht hproof.2.2) (by norm_num; exact h)
    norm_num [supportRate] at hx ⊢
    exact hx

end

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.relation_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} (hr : r.premise tb = true) :
    0 ≤ SignedPoly.evaluate r.terms V := by
  by_cases h_equation : r.equation = true
  · rw [Relation.eq_zero_of_equation h_equation]
  cases r with
  | contact i =>
    fin_cases i <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,physicalPoint,coordinates,sarea]
    · linarith only [S.anchor_bounds.1.trans S.anchors.2.1,S.anchor_bounds.2.2.1]
    · nlinarith only [mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
        (sub_nonneg.mpr S.anchors.2.1)]
    · nlinarith only [mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le
        (sub_nonneg.mpr S.anchors.2.2.2.2.1)]
  | anchorQuad alternate =>
    cases alternate <;>
      norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,physicalPoint,coordinates,sarea] <;>
      nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1) (sub_nonneg.mpr S.anchors.2.2.2.2.1)]
  | quad q ps alt =>
    obtain ⟨a,b,c,d⟩ := q
    have hq := S.domain.quad_checked ht (show areaQuadOK tb (a,b,c,d) true ps = true from hr)
    have hsum : sarea (V a) (V b) (V c)+sarea (V a) (V c) (V d) =
        sarea (V a) (V b) (V d)+sarea (V b) (V c) (V d) := by
      unfold sarea
      ring
    cases alt <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,quadArea] at hq ⊢ <;>
      linarith only [hq,hsum]
  | supportPent p sg =>
    obtain ⟨a,b,c,d,e⟩ := p
    simp only [Relation.premise,Bool.and_eq_true] at hr
    have hp := S.domain.pentagon_support ht hr.1 hr.2
    cases sg <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea] at hp ⊢ <;>
      nlinarith only [hp]
  | supportQuad q ps sg i =>
    obtain ⟨a,b,c,d⟩ := q
    have hp := S.domain.quad_support ht hr
    cases sg <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea,Rat.cast_mul] at hp ⊢ <;>
      nlinarith only [hp]
  | mesh l sg i =>
    have hm := S.domain.mesh_labelled ht (show meshOK tb l sg = true from hr)
    rcases horder : positiveOrder l sg with ⟨a,b,c,y,z,x⟩
    simp only [horder] at hm
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hm.1
    have hsub := S.domain.selection [a,b,c,x,y,z] (by simp) hLt hnd
    have cfg : atLabels V [a,b,c,x,y,z] = ![V a,V b,V c,V x,V y,V z] := by
      funext j
      fin_cases j <;> rfl
    rw [cfg] at hsub
    have ha := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c)
      (S.square_physical ⟨a,hLt a (by simp)⟩) (S.square_physical ⟨b,hLt b (by simp)⟩)
      (S.square_physical ⟨c,hLt c (by simp)⟩)
    rw [triangleArea_eq,abs_of_pos hm.2.1] at ha
    have h' := mesh_bounds hm.2.1 (by linarith only [ha]) hm.2.2 hsub
    fin_cases i <;>
      norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,horder,Fin.ext_iff] <;>
      first
      | linarith only [h'.2.1]
      | linarith only [h'.2.2.1]
      | linarith only [h'.2.2.2.1]
      | linarith only [h'.2.2.2.2.2]
  | _ => simp [Relation.equation] at h_equation

theorem Core.index_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} {sg : Bool} {p : Polynomial}
    (hc : r.index tb sg = some p) : 0 ≤ p.eval (areaVars V) := by
  cases sg
  · simp only [Relation.index,Bool.false_or,Bool.false_eq_true,ite_false] at hc
    split_ifs at hc with h
    simp only [Bool.and_eq_true] at h
    rw [SignedPoly.index_sound ht hc,SignedPoly.negate_eval,Relation.eq_zero_of_equation h.2]
    simp
  · simp only [Relation.index,Bool.true_or,Bool.and_true,ite_true] at hc
    split_ifs at hc with h
    rw [SignedPoly.index_sound ht hc]
    exact S.relation_nonneg ht h

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
