module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Setting
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
public import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! All initial determinant signs in the single right-pair, top-point root. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open TwoLowerSideTop (coordinates physicalPoint)
open SidePairOppositeCentral (anchorSigns rightSigns)
open Cover SignTrace

def contactFacts : List SFact :=
  [Bracket.fact (0,1,2) false,Bracket.fact (0,1,3) false,Bracket.fact (0,1,4) false,
   Bracket.fact (0,2,3) true,Bracket.fact (0,2,4) true,Bracket.fact (0,3,4) true,
   Bracket.fact (1,2,3) true,Bracket.fact (1,2,4) true,Bracket.fact (1,3,4) true,Bracket.fact (2,3,4) true]

def crossFacts : List SFact :=
  [Bracket.fact (0,7,8) true,Bracket.fact (0,7,9) true,Bracket.fact (0,8,9) true,
   Bracket.fact (3,7,8) false,Bracket.fact (2,7,8) true,Bracket.fact (3,7,9) false,
   Bracket.fact (3,8,9) false,Bracket.fact (0,5,6) true]

def edgeFacts (u : ℕ) (xs : List ((ℕ × ℕ) × Bool)) : List SFact :=
  xs.map fun ((a,b),sg) => Bracket.fact (a,b,u) sg

def centralEdges : List ((ℕ × ℕ) × Bool) :=
  [((0,1),false),((0,2),true),((1,2),true),((1,4),false),((2,3),true),((3,4),true)]

def rightEdges : List ((ℕ × ℕ) × Bool) :=
  [((0,1),false),((0,2),true),((1,2),true),((1,4),false),((2,3),false),((3,4),true),
   ((0,3),false),((0,4),false),((1,3),false),((2,4),false)]

def topEdges : List ((ℕ × ℕ) × Bool) :=
  [((0,1),false),((0,2),true),((1,2),true),((1,4),false),((2,3),true),((3,4),false),
   ((0,3),true),((0,4),false),((1,3),true),((2,4),false)]

def initial : List SFact :=
  contactFacts ++ crossFacts ++ edgeFacts 5 centralEdges ++ edgeFacts 6 centralEdges ++
    edgeFacts 7 rightEdges ++ edgeFacts 8 rightEdges ++ edgeFacts 9 topEdges

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem flip {A B X : Point} (hp : 0 < sarea A B X) : sarea B A X < 0 := by
  rw [sarea_swap₁₂]
  exact neg_neg_of_pos hp

theorem SideCore.leg_signs (S : SideCore h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (![Y,Z,P,Q,R] i) < 0 ∧ 0 < sarea O C (![Y,Z,P,Q,R] i) := by
  obtain ⟨hx,hy⟩ := S.legs i
  unfold sarea
  constructor <;> norm_num <;> linarith only [hx,hy]

theorem Core.leg_signs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (![Y,Z,P,Q,R] i) < 0 ∧ 0 < sarea O C (![Y,Z,P,Q,R] i) :=
  S.toSideCore.leg_signs i

theorem Core.top_od (S : Core h c d f Y Z P Q R) : 0 < sarea O D R := by
  have sq : R ∈ unitSquare := S.square 4
  have pos := TopPair.top_position S.anchors sq S.topR
  unfold sarea
  linarith only [pos.2,mul_nonneg S.anchors.1.le (sub_nonneg.mpr sq.2.1)]

theorem Core.top_of (S : Core h c d f Y Z P Q R) : sarea O F R < 0 := by
  have sq : R ∈ unitSquare := S.square 4
  have pos := TopPair.top_position S.anchors sq S.topR
  unfold sarea
  linarith only [pos.1,mul_nonneg S.anchors.2.2.2.1.le (sub_nonneg.mpr sq.2.2.2)]

theorem Core.top_other_edges (S : Core h c d f Y Z P Q R) :
    0 < sarea H C R ∧ sarea H F R < 0 ∧ 0 < sarea C D R ∧
      0 < sarea H D R ∧ sarea C F R < 0 := by
  have sq : R ∈ unitSquare := S.square 4
  have pos := TopPair.top_position S.anchors sq S.topR
  have ac := anchorSigns S.anchors
  have cap := top_cap_mem S.anchors sq S.topR
  have nn {A B : Point} (hd : 0 ≤ sarea A B D) (hf : 0 ≤ sarea A B F)
      (hc : 0 ≤ sarea A B (1,1)) : 0 ≤ sarea A B R := by
    apply EightBoundary.sarea_nonneg_of_hull cap
    intro U hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    exacts [hd,hf,hc]
  have pos' {a b : ℕ} (ha : a < 10) (hb : b < 10) (hab : a ≠ b) (har : a ≠ 9) (hbr : b ≠ 9)
      (hs : 0 ≤ sarea (V a) (V b) (V 9)) : 0 < sarea (V a) (V b) (V 9) :=
    lt_of_le_of_ne hs (S.domain.nonzero ha hb (by decide) hab hbr har).symm
  have hc : 0 < sarea H C R := by
    apply pos' (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply nn ac.hcd.le ac.hcf.le
    unfold sarea
    linarith only [mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
      (sub_nonneg.mpr S.anchors.2.2.1.le),S.anchors.1,S.anchors.2.1]
  have hf : sarea H F R < 0 := by
    unfold sarea
    linarith only [mul_pos (sub_pos.mpr S.anchors.2.2.1) (sub_pos.mpr pos.1),
      mul_nonneg S.anchors.2.2.2.1.le (sub_nonneg.mpr sq.2.2.2)]
  have cd : 0 < sarea C D R := by
    unfold sarea
    linarith only [mul_pos (sub_pos.mpr S.anchors.2.2.2.2.2) (sub_pos.mpr pos.2),
      mul_nonneg S.anchors.1.le (sub_nonneg.mpr sq.2.1)]
  have hd : 0 < sarea H D R := by
    apply pos' (a := 1) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply nn (by rw [sarea_self₂₃]) ac.hdf.le
    unfold sarea
    linarith only [S.anchors.2.1,S.anchors.2.2.1]
  have cf : sarea C F R < 0 := by
    apply flip
    apply pos' (a := 4) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    have fd : 0 ≤ sarea F C D := by rw [← sarea_cycle F C D]; exact ac.cdf.le
    apply nn fd (by rw [sarea_self₁₃])
    unfold sarea
    linarith only [S.anchors.2.2.2.2.1,S.anchors.2.2.2.2.2]
  exact ⟨hc,hf,cd,hd,cf⟩

theorem Core.contact_facts (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) contactFacts := by
  have a := anchorSigns S.anchors
  intro fact hf
  simp only [contactFacts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply Bracket.fact_intro
  exacts [a.ohc,a.ohd,a.ohf,a.ocd,a.ocf,a.odf,a.hcd,a.hcf,a.hdf,a.cdf]

theorem Core.cross_facts (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) crossFacts := by
  have top : f < R.1 ∧ d < R.2 := TopPair.top_position S.anchors (S.square 4) S.topR
  have right {T : Point} (sq : T ∈ unitSquare) (reg : InCell h c d f T .right)
      (hx : 0 < T.1) : 0 < sarea O T R ∧ sarea D T R ≤ 0 := by
    have c := right_point_coordinates S.anchors sq reg
    have e : sarea O T R = T.1*sarea O D R - R.1*sarea O D T := by unfold sarea; ring
    have sqr : R ∈ unitSquare := S.square 4
    refine ⟨by rw [e]; linarith only [mul_pos hx S.top_od, mul_nonpos_of_nonneg_of_nonpos sqr.1 c.2.le],?_⟩
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr sq.2.1) (sub_nonneg.mpr top.2.le),
      mul_nonneg (sub_nonneg.mpr c.1.le) (sub_nonneg.mpr sqr.2.1)]
  have p0 : 0 < P.1 := by
    have g : (93/1000 : ℝ) ≤ h*P.1 := (S.legs 2).1
    exact pos_of_mul_pos_right (show 0 < h*P.1 by linarith only [g]) (S.anchors.1.trans_le S.anchors.2.1).le
  have q0 : 0 < Q.1 := by
    have g : (93/1000 : ℝ) ≤ h*Q.1 := (S.legs 3).1
    exact pos_of_mul_pos_right (show 0 < h*Q.1 by linarith only [g]) (S.anchors.1.trans_le S.anchors.2.1).le
  have p := right (S.square 2) S.rightP p0
  have q := right (S.square 3) S.rightQ q0
  have np : sarea D P R ≠ 0 :=
    S.domain.nonzero (a := 3) (b := 7) (c := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have nq : sarea D Q R ≠ 0 :=
    S.domain.nonzero (a := 3) (b := 8) (c := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro fact hf
  simp only [crossFacts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply Bracket.fact_intro
  exacts [S.innerO.2.1,p.1,q.1,flip S.innerC.2.2,S.innerC.2.1,lt_of_le_of_ne p.2 np,lt_of_le_of_ne q.2 nq,S.radial]

theorem Core.central_facts (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (ht : InCell h c d f (![Y,Z,P,Q,R] i) .central) :
    AllHold (SFact.Holds V) (edgeFacts (5+i.val) centralEdges) := by
  have eq : V (5+i.val) = ![Y,Z,P,Q,R] i := by rcases hi with rfl | rfl <;> rfl
  obtain ⟨oh,oc⟩ := S.leg_signs i
  intro fact hf
  obtain ⟨⟨⟨a,b⟩,sg⟩,hh,rfl⟩ := List.mem_map.mp hf
  simp only [centralEdges,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with e | e | e | e | e | e <;> cases e
  all_goals apply Bracket.fact_intro; simp only [Bracket.eval,eq]
  exacts [oh,oc,ht.1,flip ht.2.2.2,ht.2.1,ht.2.2.1]

theorem Core.right_facts (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 2 ∨ i = 3) (ht : InCell h c d f (![Y,Z,P,Q,R] i) .right) :
    AllHold (SFact.Holds V) (edgeFacts (5+i.val) rightEdges) := by
  have eq : V (5+i.val) = ![Y,Z,P,Q,R] i := by rcases hi with rfl | rfl <;> rfl
  obtain ⟨oh,oc⟩ := S.leg_signs i
  have r := rightSigns S.anchors (S.square i) ht
  intro fact hf
  obtain ⟨⟨⟨a,b⟩,sg⟩,hh,rfl⟩ := List.mem_map.mp hf
  simp only [rightEdges,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with e | e | e | e | e | e | e | e | e | e <;> cases e
  all_goals apply Bracket.fact_intro; simp only [Bracket.eval,eq]
  exacts [oh,oc,r.hc,r.hf,r.cd,r.df,r.od,r.of_,r.hd,r.cf]

theorem Core.top_facts (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) (edgeFacts 9 topEdges) := by
  obtain ⟨oh,oc⟩ := S.leg_signs 4
  obtain ⟨hc,hf,cd,hd,cf⟩ := S.top_other_edges
  intro fact hmem
  obtain ⟨⟨⟨a,b⟩,sg⟩,hh,rfl⟩ := List.mem_map.mp hmem
  change ((a,b),sg) ∈ topEdges at hh
  simp only [topEdges,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with e | e | e | e | e | e | e | e | e | e <;> cases e <;> apply Bracket.fact_intro
  exacts [oh,oc,hc,hf,cd,S.topR,S.top_od,S.top_of,hd,cf]

theorem Core.initial_signs (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) initial :=
  (((((S.contact_facts.append S.cross_facts).append (S.central_facts 0 (Or.inl rfl) S.centralY)).append
    (S.central_facts 1 (Or.inr rfl) S.centralZ)).append
    (S.right_facts 2 (Or.inl rfl) S.rightP)).append (S.right_facts 3 (Or.inr rfl) S.rightQ)).append S.top_facts

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
