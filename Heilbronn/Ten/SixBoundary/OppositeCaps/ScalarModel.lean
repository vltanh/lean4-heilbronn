module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Upper
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations
public import Heilbronn.Ten.Hulls.PentagonEarBounds

/-! The physical box and actual area intervals used in the opposite-side tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Cover SignTrace IntervalCertificate
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)
open TwoLowerSide (physical vertices)
open UpperSidePairTop (coords)
open UpperPairSidePair (signed_clause)
open UpperPairSidePair.ScalarTrace (Clause Step references references_sound)
open OneCorner.LowerCentralSidePair (Domain Endpoint areaIndex areaVars valid signed_areaVars_index
  Relation SignedPoly scalarBox scalarBox_sound orientedPoint orientedPoint_area polygon5OK polarity
  PentagonLabels supportRate)
open OneCorner.Pentagon (QuadLabels hasSign hasSign_sound)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

/-- The common starting coordinate box of the opposite-side trees. -/
def coarseBox : Box := List.ofFn fun i : Fin 14 => (upperBoxLower i, upperBoxUpper i)

theorem Placement.coarseBox_holds (p : Placement a h b c e f X)
    (hP : InPolygon V (X 0)) (hQ : InPolygon V (X 1)) :
    coarseBox.Holds (coords a h b c e f X) := by
  intro i
  by_cases hi : i < 14
  · let j : Fin 14 := ⟨i,hi⟩
    change ((coarseBox.lower j : ℚ) : ℝ) ≤ coords a h b c e f X j ∧
      coords a h b c e f X j ≤ (coarseBox.upper j : ℚ)
    have hlo (k : Fin 14) : coarseBox.lower k = upperBoxLower k := by fin_cases k <;> rfl
    have hhi (k : Fin 14) : coarseBox.upper k = upperBoxUpper k := by fin_cases k <;> rfl
    rw [hlo,hhi]
    simpa [coords,j.isLt] using p.initial_box hP hQ j
  · unfold Box.lower Box.upper coords
    have hn : coarseBox[i]? = none := List.getElem?_eq_none (by simpa [coarseBox] using hi)
    simp [hi,List.getD_eq_getElem?_getD,hn]

theorem Placement.actual_square (p : Placement a h b c e f X) (i : Fin 10) :
    sixConfig a h b c e f X i ∈ unitSquare := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,ha.le.trans hae,heh.trans hh.le⟩
  · exact ⟨hb.le.trans hbf,hfc.trans hc.le,zero_le_one,le_rfl⟩
  · exact p.square 0
  · exact p.square 1
  · exact p.square 2
  · exact p.square 3

theorem Placement.domain (p : Placement a h b c e f X) : Domain W := by
  have he : (fun i : Fin 10 => W i.val) = sixConfig a h b c e f X := by
    funext i
    simp only [vertices,Nat.mod_eq_of_lt i.isLt,Fin.eta]
  constructor
  · rw [he]
    exact p.clearance
  · intro i
    change ((fun k : Fin 10 => W k.val) i) ∈ unitSquare
    rw [he]
    exact p.actual_square i

theorem floor_seed {U : ℕ → Point} {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (t : Bracket) (sg : Bool) (value : ℚ)
    (hv : valid t = true) (hs : t.read tb = some sg)
    (hf : (value : ℝ) ≤ sgArea sg (t.eval U)) :
    (⟨areaIndex t,true,value⟩ : Endpoint).Holds (areaVars U) := by
  rw [signed_areaVars_index t sg h hv hs] at hf
  exact hf

theorem support_pent_clause {U : ℕ → Point} (S : Domain U)
    {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (p : OneCorner.LowerCentralSidePair.PentagonLabels) (sg : Bool)
    (hr : (Relation.supportPent p sg).premise tb = true)
    (hc : ((Relation.supportPent p sg).index tb true).isSome = true) :
    Clause.Holds (areaVars U) [((Relation.supportPent p sg).index tb true).getD []] := by
  have e : (Relation.supportPent p sg).index tb true = (Relation.supportPent p sg).terms.index tb := by
    simp only [Relation.index,Bool.true_or,Bool.and_true,hr,ite_true]
  rw [e] at hc ⊢
  apply signed_clause h (Relation.supportPent p sg).terms _ hc
  obtain ⟨a,b,c,d,e⟩ := p
  simp only [Relation.premise,Bool.and_eq_true] at hr
  have hp := S.pentagon_support h hr.1 hr.2
  cases sg <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,
    OneCorner.LowerCentralSidePair.polarity,sgArea] at hp ⊢ <;> nlinarith only [hp]

theorem support_quad_clause {U : ℕ → Point} (S : Domain U)
    {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (q : QuadLabels) (points : List ℕ) (sg : Bool) (mode : Fin 3)
    (hr : (Relation.supportQuad q points sg mode).premise tb = true)
    (hc : ((Relation.supportQuad q points sg mode).index tb true).isSome = true) :
    Clause.Holds (areaVars U) [((Relation.supportQuad q points sg mode).index tb true).getD []] := by
  let rel := Relation.supportQuad q points sg mode
  have e : rel.index tb true = rel.terms.index tb := by
    change rel.premise tb = true at hr
    simp only [Relation.index,Bool.true_or,Bool.and_true,hr,ite_true]
  change (rel.index tb true).isSome = true at hc
  change Clause.Holds (areaVars U) [(rel.index tb true).getD []]
  rw [e] at hc ⊢
  apply signed_clause h rel.terms _ hc
  obtain ⟨a,b,c,d⟩ := q
  have hp := S.quad_support h hr
  cases sg <;> norm_num [rel,Relation.terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea,Rat.cast_mul]
    at hp ⊢ <;> nlinarith only [hp]

/-- The signed anchor comparisons used by the scalar appendices. -/
theorem Placement.anchor_orders (p : Placement a h b c e f X) :
    sarea (0,a) (b,0) (c,0) ≤ sarea (b,0) (c,0) (1,e) ∧
    sarea (b,0) (c,0) (1,e) ≤ sarea (b,0) (c,0) (0,h) ∧
    sarea (0,a) (b,0) (0,h) ≤ sarea (0,a) (f,1) (0,h) ∧
    sarea (0,a) (f,1) (0,h) ≤ sarea (0,a) (c,0) (0,h) := by
  obtain ⟨_,hah,_,_,hbc,_,hea,heh,hfb,hcf⟩ := p.anchors
  refine ⟨?_,?_,?_,?_⟩ <;> unfold sarea
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hea) (sub_pos.mpr hbc).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr heh) (sub_pos.mpr hbc).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hfb) (sub_pos.mpr hah).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hcf) (sub_pos.mpr hah).le]

theorem Placement.upper_area (p : Placement a h b c e f X) :
    sarea (0,h) (c,0) (1,e) + sarea (0,h) (1,e) (f,1) ≤ 1 ∧
    sarea (0,h) (c,0) (f,1) + sarea (c,0) (1,e) (f,1) ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,_,heh,_,hcf⟩ := p.anchors
  have hp := mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hcf)
  constructor <;> unfold sarea <;> nlinarith only [hp]

theorem square_floor {U : ℕ → Point} {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (t : Bracket) (sg : Bool) (root value : ℚ) (hv : valid t = true)
    (hs : t.read tb = some sg) (hr : root^2 ≤ value)
    (he : (⟨areaIndex t,true,value⟩ : Endpoint).Holds (areaVars U)) :
    (root : ℝ)^2 ≤ sgArea sg (t.eval U) := by
  change (value : ℝ) ≤ areaVars U (areaIndex t) at he
  rw [← signed_areaVars_index t sg h hv hs] at he
  exact (show (root : ℝ)^2 ≤ value by exact_mod_cast hr).trans he

def earSupportTerms (p : PentagonLabels) (sg : Bool) (rate : ℚ) : SignedPoly :=
  let (a,b,_,d,e) := p
  [(1,[(a,b,e),(a,d,e)]),(-rate*polarity sg,[(a,b,e)]),(rate*polarity sg,[(a,b,d)])]

/-- The three ear floors and the diagonal gap strengthen a pentagon support factor. -/
theorem ear_support_gap_clause {U : ℕ → Point} {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (i j k l m : ℕ) (sg : Bool) (u v w g rate : ℚ)
    (hP : polygon5OK tb (i,j,k,l,m) sg = true) (hRate : rate = (u+v+w)^2+g)
    (hU : (u:ℝ)^2 ≤ sgArea sg (Bracket.eval U (i,j,k)))
    (hV : (v:ℝ)^2 ≤ sgArea sg (Bracket.eval U (j,k,l)))
    (hW : (w:ℝ)^2 ≤ sgArea sg (Bracket.eval U (k,l,m)))
    (hg : 0 ≤ g)
    (hgap : 0 < sgArea sg (Bracket.eval U (i,j,m))-sgArea sg (Bracket.eval U (i,j,l)) →
      (g : ℝ) ≤ sgArea sg (Bracket.eval U (i,j,m))-sgArea sg (Bracket.eval U (i,j,l)))
    (hC : ((earSupportTerms (i,j,k,l,m) sg rate).index tb).isSome = true) :
    Clause.Holds (areaVars U) [((earSupportTerms (i,j,k,l,m) sg rate).index tb).getD []] := by
  let A := orientedPoint sg (U i)
  let B := orientedPoint sg (U j)
  let C := orientedPoint sg (U k)
  let D := orientedPoint sg (U l)
  let E := orientedPoint sg (U m)
  have hpos {a b c : ℕ} (ht : hasSign tb (a,b,c) sg = true) :
      0 < sarea (orientedPoint sg (U a)) (orientedPoint sg (U b)) (orientedPoint sg (U c)) := by
    rw [orientedPoint_area]
    change 0 < sgArea sg (Bracket.eval U (a,b,c))
    rw [sgArea_eq_abs (hasSign_sound h ht)]
    exact abs_pos.mpr (orient_ne_zero (hasSign_sound h ht))
  simp only [polygon5OK,List.all_eq_true] at hP
  have hconvex : IsConvexPolygon ![A,B,C,D,E] := by
    intro a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact False.elim (by revert hab hbc; decide)
      | exact hpos (hP _ (by simp))
  have hp := PentagonSupport.ear_product_bound hconvex (g := (g : ℝ))
    (by simpa [A,B,C,orientedPoint_area,Bracket.eval] using hU)
    (by simpa [B,C,D,orientedPoint_area,Bracket.eval] using hV)
    (by simpa [C,D,E,orientedPoint_area,Bracket.eval] using hW)
    (by exact_mod_cast hg)
    (by simpa [A,B,D,E,orientedPoint_area,Bracket.eval] using hgap)
  have hr : (rate : ℝ) = ((u:ℝ)+v+w)^2+(g:ℝ) := by exact_mod_cast hRate
  dsimp only [A,B,D,E] at hp
  rw [← hr,orientedPoint_area,orientedPoint_area,orientedPoint_area] at hp
  apply signed_clause h _ _ hC
  cases sg <;> norm_num [earSupportTerms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea] at hp ⊢ <;>
    nlinarith only [hp]

/-- The support factor from the ear floors alone. -/
theorem ear_support_clause {U : ℕ → Point} {tb : List SFact} (h : AllHold (SFact.Holds U) tb)
    (i j k l m : ℕ) (sg : Bool) (u v w rate : ℚ)
    (hP : polygon5OK tb (i,j,k,l,m) sg = true) (hRate : rate = (u+v+w)^2)
    (hU : (u:ℝ)^2 ≤ sgArea sg (Bracket.eval U (i,j,k)))
    (hV : (v:ℝ)^2 ≤ sgArea sg (Bracket.eval U (j,k,l)))
    (hW : (w:ℝ)^2 ≤ sgArea sg (Bracket.eval U (k,l,m)))
    (hC : ((earSupportTerms (i,j,k,l,m) sg rate).index tb).isSome = true) :
    Clause.Holds (areaVars U) [((earSupportTerms (i,j,k,l,m) sg rate).index tb).getD []] :=
  ear_support_gap_clause h i j k l m sg u v w 0 rate hP (by simpa using hRate) hU hV hW
    le_rfl (by simpa using fun (hz : 0 < sgArea sg (Bracket.eval U (i,j,m))-
      sgArea sg (Bracket.eval U (i,j,l))) => hz.le) hC

theorem nonneg_of_index_clause {U : ℕ → Point} {tb : List SFact} {p : SignedPoly}
    (h : AllHold (SFact.Holds U) tb) (hi : (p.index tb).isSome = true)
    (hc : Clause.Holds (areaVars U) [(p.index tb).getD []]) : 0 ≤ p.evaluate U := by
  rcases he : p.index tb with _ | r
  · simp [he] at hi
  · obtain ⟨q,hq,hq0⟩ := hc
    simp only [he,Option.getD_some,List.mem_singleton] at hq
    subst q
    rwa [← SignedPoly.index_sound h he]

/-- Discard endpoints whose last use in a scalar trace has passed. -/
theorem retain_endpoints {U : ℕ → Point} {known kept : List Endpoint} {indices : List ℕ}
    (h : ∀ e ∈ known, e.Holds (areaVars U)) (hr : references known indices = some kept) :
    ∀ e ∈ kept, e.Holds (areaVars U) := by
  intro e he
  exact h e (references_sound hr e he)

theorem Placement.simple_cap_costs (p : Placement a h b c e f X) :
    4*(93/1000:ℝ) ≤ e*(1-b) ∧ 4*(93/1000:ℝ) ≤ f*(1-a) := by
  obtain ⟨hR,hS⟩ := p.depth_factors
  have he := p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1
  have hf := p.anchors.2.2.2.1.trans_le p.anchors.2.2.2.2.2.2.2.2.1
  constructor
  · nlinarith only [hR,mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1,
      mul_nonneg he.le (sub_nonneg.mpr (p.square 2).2.1)]
  · nlinarith only [hS,mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1,
      mul_nonneg hf.le (sub_nonneg.mpr (p.square 3).2.2.2)]

theorem orient_of_opposite_ceiling {x cap : ℝ} (sg : Bool)
    (harea : 93/1000 ≤ |x|) (hcap : (if sg then -x else x) ≤ cap)
    (hsmall : cap < 93/1000) : OrientHolds sg x := by
  cases sg <;> simp [OrientHolds] at hcap ⊢
  · by_contra! hn
    rw [abs_of_nonneg hn] at harea
    linarith only [harea,hcap,hsmall]
  · by_contra! hn
    rw [abs_of_nonpos hn] at harea
    linarith only [harea,hcap,hsmall]

/-- A corner check keeps repeated occurrences of a scalar variable dependent. -/
def cornerCut (p : Polynomial) (sources : List Endpoint) (out : Endpoint) : Bool :=
  let b := scalarBox sources
  p.multiaffine && if out.lower then p.lowerCut b.1 b.2 out.index out.value
    else p.upperCut b.1 b.2 out.index out.value

theorem cornerCut_sound {p : Polynomial} {sources : List Endpoint} {out : Endpoint} {x : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : ∀ e ∈ sources, e.Holds x)
    (hp : 0 ≤ p.eval x) (hc : cornerCut p sources out = true) : out.Holds x := by
  have hb := scalarBox_sound hx hs
  simp only [cornerCut,Bool.and_eq_true] at hc
  rcases he : out.lower with _ | _
  · simpa only [Endpoint.Holds,he,Bool.false_eq_true,ite_false] using
      p.upperCut_sound hc.1 _ _ _ _ x (fun i _ => hb i) (hb out.index).2
        (by simpa only [he,Bool.false_eq_true,ite_false] using hc.2) hp
  · simpa only [Endpoint.Holds,he,ite_true] using
      p.lowerCut_sound hc.1 _ _ _ _ x (fun i _ => hb i) (hb out.index).1
        (by simpa only [he,ite_true] using hc.2) hp

/-- A correlated scalar cut uses only the earlier endpoints named by its row. -/
theorem corner_replay {U : ℕ → Point} {known sources : List Endpoint} {ids : List ℕ}
    {out : Endpoint} {c : Clause}
    (hx : ∀ i, 0 ≤ areaVars U i ∧ areaVars U i ≤ 1)
    (hk : ∀ e ∈ known, e.Holds (areaVars U)) (hr : c.Holds (areaVars U))
    (hf : references known ids = some sources)
    (hc : c.all (fun p => cornerCut p sources out) = true) :
    ∀ e ∈ out::known, e.Holds (areaVars U) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · obtain ⟨p,hp,hv⟩ := hr
    exact cornerCut_sound hx (fun e he => hk e (references_sound hf e he)) hv
      (List.all_eq_true.mp hc p hp)
  · exact hk e he

def Step.checkWithCorners (tb : List SFact) (rules : List Clause)
    (known : List Endpoint) (step : Step) : Bool :=
  step.check tb rules known || match step.rule with
  | .barycentric _ => false
  | .polynomial i =>
    match references known step.premises, rules[i]? with
    | some src, some c => c.all (fun p => cornerCut p src step.bound)
    | _, _ => false

private theorem Step.soundWithCorners {U : ℕ → Point} {tb : List SFact}
    {rules : List Clause} {known : List Endpoint} {step : Step}
    (ht : AllHold (SFact.Holds U) tb) (hx : ∀ i, 0 ≤ areaVars U i ∧ areaVars U i ≤ 1)
    (hr : ∀ c ∈ rules, c.Holds (areaVars U)) (hk : ∀ e ∈ known, e.Holds (areaVars U))
    (hc : Step.checkWithCorners tb rules known step = true) : step.bound.Holds (areaVars U) := by
  simp only [Step.checkWithCorners,Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact Step.sound ht hx hr hk h
  · cases hp : step.rule with
    | barycentric r => simp [hp] at h
    | polynomial i =>
      rcases hs : references known step.premises with _ | src
      · simp [hp,hs] at h
      rcases hi : rules[i]? with _ | c
      · simp [hp,hs,hi] at h
      simp only [hp,hs,hi] at h
      obtain ⟨p,hp,hp0⟩ := hr c (List.mem_of_getElem? hi)
      exact cornerCut_sound hx (fun e he => hk e (references_sound hs e he)) hp0
        (List.all_eq_true.mp h p hp)

/-- Replay the ordinary scalar rules with joint corner checks when needed. -/
def replayWithCorners (tb : List SFact) (rules : List Clause) (known : List Endpoint) :
    List Step → Option (List Endpoint)
  | [] => some known
  | s::ss => if Step.checkWithCorners tb rules known s then
      replayWithCorners tb rules (s.bound::known) ss else none

theorem replayWithCorners_sound {U : ℕ → Point} {tb : List SFact} {rules : List Clause}
    {known out : List Endpoint} {steps : List Step}
    (ht : AllHold (SFact.Holds U) tb) (hx : ∀ i, 0 ≤ areaVars U i ∧ areaVars U i ≤ 1)
    (hr : ∀ c ∈ rules, c.Holds (areaVars U)) (hk : ∀ e ∈ known, e.Holds (areaVars U))
    (hc : replayWithCorners tb rules known steps = some out) : ∀ e ∈ out, e.Holds (areaVars U) := by
  induction steps generalizing known with
  | nil =>
    have he : known = out := by simpa [replayWithCorners,eq_comm] using hc
    rwa [← he]
  | cons s ss ih =>
    simp only [replayWithCorners] at hc
    split_ifs at hc with hs
    apply ih ?_ hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Step.soundWithCorners ht hx hr hk hs
    · exact hk e he

end Heilbronn.Ten.SixBoundary.OppositeCaps
