module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (0,5,8),false,(568173320487/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (568173320487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 0 3 2 4 5 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .affine (2,4,5,8)

def clause2 : Clause := [(relation2.index facts true).getD []]

def terms3 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((-1),[(0,2,5),(0,5,8)]), ((-1718721/1000000),[(0,2,5)]), ((1718721/1000000),[(0,2,8)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 2)
        (c := 3) (d := 8) (e := 5) (by decide +kernel)
      have he0 := box_seed hbox hs (0,2,3) true true
          [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((479/1000) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (479/1000)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation7 : Relation := .fan (0,3,5) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (2,4,5) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 3 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (0,3,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,4,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 5 7 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 0 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 8 9 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   clause3_holds S hs,
   clause4_holds S hs,
   clause5_holds S hs,
   clause6_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[26, 9, 23, 14, 1],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[24, 33, 11, 37, 23, 34, 6],⟨areaIndex (2,5,7),true,(4273/31250)⟩⟩,
   .regular ⟨.polynomial 2,[23, 1, 11],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 3,[34],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 4,[22],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 5,[32],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 5,[3],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[10, 16, 36, 37, 42, 29, 5],⟨areaIndex (2,7,8),true,(49121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 25, 30, 33, 4, 41, 39],⟨areaIndex (0,5,7),true,(279/1000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[10, 18, 23, 25, 35, 6],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .support 6 ⟨areaIndex (0,2,5), areaIndex (0,5,8), areaIndex (0,2,8), (1718721/1000000)⟩ [6, 12] ⟨areaIndex (0,2,8),true,(11673/62500)⟩, .regular ⟨.polynomial 7,[43, 2, 26],⟨areaIndex (0,3,5),true,(93/200)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(93/200)⟩, ⟨areaIndex (0,2,8),true,(11673/62500)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(49121/500000)⟩, ⟨areaIndex (2,3,4),false,(87917/125000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (2,5,7),true,(4273/31250)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 8,[33, 2, 21],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 22, 44, 27, 14],⟨areaIndex (0,5,8),true,(14809/125000)⟩⟩,
   .regular ⟨.polynomial 0,[40, 23, 1, 28, 15],⟨areaIndex (2,5,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 10,[51, 24, 41, 45, 11, 31, 19],⟨areaIndex (2,4,8),true,(48869/500000)⟩⟩,
   .regular ⟨.polynomial 11,[52, 24, 4, 8, 12, 29, 11],⟨areaIndex (0,7,8),true,(16127/125000)⟩⟩, .regular ⟨.polynomial 12,[49, 0, 30],⟨areaIndex (0,3,8),true,(39377/125000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 4, 27],⟨areaIndex (0,4,5),true,(38059/125000)⟩⟩, .regular ⟨.polynomial 2,[3, 4, 28],⟨areaIndex (2,4,5),true,(152331/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(38059/125000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(347669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 39, 44, 47, 1, 10, 3],⟨areaIndex (0,5,7),true,(162971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[1, 40, 45, 48, 12, 5, 53],⟨areaIndex (0,7,8),true,(27047/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(27047/200000)⟩, ⟨areaIndex (0,5,7),true,(162971/500000)⟩, ⟨areaIndex (2,3,4),false,(347669/500000)⟩,
   ⟨areaIndex (0,2,5),true,(38059/125000)⟩, ⟨areaIndex (2,4,5),true,(152331/500000)⟩, ⟨areaIndex (0,4,5),true,(38059/125000)⟩,
   ⟨areaIndex (0,3,8),true,(39377/125000)⟩, ⟨areaIndex (0,7,8),true,(16127/125000)⟩, ⟨areaIndex (2,4,8),true,(48869/500000)⟩,
   ⟨areaIndex (2,5,8),true,(28481/250000)⟩, ⟨areaIndex (0,5,8),true,(14809/125000)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[18, 33, 9, 8, 60, 29, 28],⟨areaIndex (0,3,8),false,(731997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[26, 34, 39, 41, 13, 6],⟨areaIndex (0,5,8),true,(3829/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[27, 35, 40, 42, 4, 21],⟨areaIndex (2,3,8),false,(75263/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[28, 36, 41, 43, 53, 7],⟨areaIndex (2,5,8),true,(459/4000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 5, 43],⟨areaIndex (0,3,5),true,(255971/500000)⟩⟩, .regular ⟨.polynomial 14,[61, 5, 42],⟨areaIndex (0,3,8),true,(64247/200000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 4, 39],⟨areaIndex (0,4,5),true,(19283/62500)⟩⟩, .regular ⟨.polynomial 8,[15, 3, 40],⟨areaIndex (2,4,5),true,(19093/62500)⟩⟩,
   .regular ⟨.polynomial 16,[68, 43, 2, 56, 5],⟨areaIndex (0,3,9),true,(156199/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 42, 2, 47, 34],⟨areaIndex (0,5,8),true,(130649/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[60, 43, 2, 48, 35],⟨areaIndex (2,5,8),true,(57441/500000)⟩⟩, .regular ⟨.polynomial 17,[43, 2, 41, 6, 42, 67, 10],⟨areaIndex (5,7,9),true,(48351/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(48351/500000)⟩, ⟨areaIndex (2,5,8),true,(57441/500000)⟩, ⟨areaIndex (0,5,8),true,(130649/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(156199/1000000)⟩, ⟨areaIndex (2,4,5),true,(19093/62500)⟩, ⟨areaIndex (0,4,5),true,(19283/62500)⟩,
   ⟨areaIndex (0,3,8),true,(64247/200000)⟩, ⟨areaIndex (0,3,5),true,(255971/500000)⟩, ⟨areaIndex (2,5,8),true,(459/4000)⟩,
   ⟨areaIndex (2,3,8),false,(75263/125000)⟩, ⟨areaIndex (0,5,8),true,(3829/31250)⟩, ⟨areaIndex (0,3,8),false,(731997/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[72, 45, 62, 66, 15, 52, 40],⟨areaIndex (2,4,8),true,(100429/1000000)⟩⟩, .regular ⟨.polynomial 18,[73, 1, 8, 57, 16, 49, 32],⟨areaIndex (0,7,9),true,(136157/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 44, 52, 0, 4, 50, 13],⟨areaIndex (5,7,9),true,(98939/1000000)⟩⟩, .regular ⟨.polynomial 13,[69, 5, 48],⟨areaIndex (0,4,5),true,(316649/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 5, 49],⟨areaIndex (2,4,5),true,(308311/1000000)⟩⟩, .regular ⟨.polynomial 20,[56, 53, 2],⟨areaIndex (3,5,9),true,(284939/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2],⟨areaIndex (0,2,5),true,(316649/1000000)⟩⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (2,3,4),false,(691689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 61, 66, 69, 1, 15, 4],⟨areaIndex (0,5,7),true,(171453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[39, 54, 10, 8, 81, 50, 49],⟨areaIndex (0,3,8),false,(146391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[47, 55, 60, 62, 17, 6],⟨areaIndex (0,5,8),true,(65971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[48, 56, 61, 63, 73, 6],⟨areaIndex (2,5,8),true,(115331/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115331/1000000)⟩, ⟨areaIndex (0,5,8),true,(65971/500000)⟩, ⟨areaIndex (0,3,8),false,(146391/200000)⟩,
   ⟨areaIndex (0,5,7),true,(171453/500000)⟩, ⟨areaIndex (2,3,4),false,(691689/1000000)⟩, ⟨areaIndex (0,2,5),true,(316649/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(284939/1000000)⟩, ⟨areaIndex (2,4,5),true,(308311/1000000)⟩, ⟨areaIndex (0,4,5),true,(316649/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(98939/1000000)⟩, ⟨areaIndex (0,7,9),true,(136157/1000000)⟩, ⟨areaIndex (2,4,8),true,(100429/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[80, 3, 63],⟨areaIndex (0,3,5),true,(264453/500000)⟩⟩, .regular ⟨.polynomial 15,[79, 2, 58],⟨areaIndex (0,4,5),true,(158971/500000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 2, 59],⟨areaIndex (2,4,5),true,(7719/25000)⟩⟩, .regular ⟨.polynomial 21,[87, 9, 2, 75, 46],⟨areaIndex (0,3,9),true,(159123/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 61, 2, 66, 53],⟨areaIndex (0,5,8),true,(134849/1000000)⟩⟩, .regular ⟨.polynomial 0,[79, 62, 2, 67, 54],⟨areaIndex (2,5,8),true,(115403/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[62, 2, 60, 5, 61, 86, 8],⟨areaIndex (5,7,9),true,(19847/200000)⟩⟩, .regular ⟨.polynomial 10,[91, 64, 81, 85, 12, 71, 59],⟨areaIndex (2,4,8),true,(25429/250000)⟩⟩,
   .regular ⟨.polynomial 18,[92, 1, 7, 76, 13, 68, 51],⟨areaIndex (0,7,9),true,(140723/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 63, 71, 0, 4, 69, 11],⟨areaIndex (5,7,9),true,(51107/500000)⟩⟩,
   .regular ⟨.polynomial 13,[88, 5, 67],⟨areaIndex (0,4,5),true,(320849/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 5, 68],⟨areaIndex (2,4,5),true,(310119/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(310119/1000000)⟩, ⟨areaIndex (0,4,5),true,(320849/1000000)⟩, ⟨areaIndex (5,7,9),true,(51107/500000)⟩,
   ⟨areaIndex (0,7,9),true,(140723/1000000)⟩, ⟨areaIndex (2,4,8),true,(25429/250000)⟩, ⟨areaIndex (5,7,9),true,(19847/200000)⟩,
   ⟨areaIndex (2,5,8),true,(115403/1000000)⟩, ⟨areaIndex (0,5,8),true,(134849/1000000)⟩, ⟨areaIndex (0,3,9),true,(159123/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(7719/25000)⟩, ⟨areaIndex (0,4,5),true,(158971/500000)⟩, ⟨areaIndex (0,3,5),true,(264453/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(320849/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(689881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 79, 84, 87, 1, 13, 3],⟨areaIndex (0,5,7),true,(10903/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[57, 72, 9, 7, 99, 68, 67],⟨areaIndex (0,3,8),false,(731933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[65, 73, 78, 80, 15, 5],⟨areaIndex (0,5,8),true,(8457/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[66, 74, 79, 81, 91, 5],⟨areaIndex (2,5,8),true,(115619/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[98, 3, 81],⟨areaIndex (0,3,5),true,(33431/62500)⟩⟩, .regular ⟨.polynomial 15,[97, 2, 76],⟨areaIndex (0,4,5),true,(10041/31250)⟩⟩,
   .regular ⟨.polynomial 8,[12, 2, 77],⟨areaIndex (2,4,5),true,(62067/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 78, 1, 83, 70],⟨areaIndex (0,5,8),true,(6817/50000)⟩⟩,
   .regular ⟨.polynomial 0,[96, 79, 1, 84, 71],⟨areaIndex (2,5,8),true,(115653/1000000)⟩⟩, .regular ⟨.polynomial 10,[107, 80, 97, 101, 10, 87, 75],⟨areaIndex (2,4,8),true,(1277/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(1277/12500)⟩, ⟨areaIndex (2,5,8),true,(115653/1000000)⟩, ⟨areaIndex (0,5,8),true,(6817/50000)⟩,
   ⟨areaIndex (2,4,5),true,(62067/200000)⟩, ⟨areaIndex (0,4,5),true,(10041/31250)⟩, ⟨areaIndex (0,3,5),true,(33431/62500)⟩,
   ⟨areaIndex (2,5,8),true,(115619/1000000)⟩, ⟨areaIndex (0,5,8),true,(8457/62500)⟩, ⟨areaIndex (0,3,8),false,(731933/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(10903/31250)⟩, ⟨areaIndex (2,3,4),false,(689881/1000000)⟩, ⟨areaIndex (0,2,5),true,(320849/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[108, 14, 5, 92, 11, 84, 67],⟨areaIndex (0,7,9),true,(35747/250000)⟩⟩, .regular ⟨.polynomial 19,[6, 79, 87, 0, 3, 85, 9],⟨areaIndex (5,7,9),true,(20691/200000)⟩⟩,
   .regular ⟨.polynomial 13,[104, 4, 83],⟨areaIndex (0,4,5),true,(16117/50000)⟩⟩, .regular ⟨.polynomial 2,[3, 4, 84],⟨areaIndex (2,4,5),true,(310813/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(16117/50000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(689187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 95, 100, 103, 1, 11, 3],⟨areaIndex (0,5,7),true,(175511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[73, 88, 8, 7, 115, 84, 83],⟨areaIndex (0,3,8),false,(365961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[81, 89, 94, 96, 13, 5],⟨areaIndex (0,5,8),true,(136503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[82, 90, 95, 97, 107, 5],⟨areaIndex (2,5,8),true,(115729/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[114, 3, 97],⟨areaIndex (0,3,5),true,(268511/500000)⟩⟩, .regular ⟨.polynomial 15,[113, 2, 92],⟨areaIndex (0,4,5),true,(322503/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(322503/1000000)⟩, ⟨areaIndex (0,3,5),true,(268511/500000)⟩, ⟨areaIndex (2,5,8),true,(115729/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(136503/1000000)⟩, ⟨areaIndex (0,3,8),false,(365961/500000)⟩, ⟨areaIndex (0,5,7),true,(175511/500000)⟩,
   ⟨areaIndex (2,3,4),false,(689187/1000000)⟩, ⟨areaIndex (0,2,5),true,(16117/50000)⟩, ⟨areaIndex (2,4,5),true,(310813/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(16117/50000)⟩, ⟨areaIndex (5,7,9),true,(20691/200000)⟩, ⟨areaIndex (0,7,9),true,(35747/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[12, 2, 93],⟨areaIndex (2,4,5),true,(310889/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 94, 1, 99, 86],⟨areaIndex (0,5,8),true,(34217/250000)⟩⟩,
   .regular ⟨.polynomial 0,[112, 95, 1, 100, 87],⟨areaIndex (2,5,8),true,(57871/500000)⟩⟩, .regular ⟨.polynomial 10,[123, 96, 113, 117, 10, 103, 91],⟨areaIndex (2,4,8),true,(102317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 14, 5, 108, 11, 100, 83],⟨areaIndex (0,7,9),true,(143851/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 95, 103, 0, 3, 101, 9],⟨areaIndex (5,7,9),true,(3247/31250)⟩⟩,
   .regular ⟨.polynomial 13,[120, 4, 99],⟨areaIndex (0,4,5),true,(80717/250000)⟩⟩, .regular ⟨.polynomial 2,[3, 4, 100],⟨areaIndex (2,4,5),true,(311059/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(80717/250000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(688941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 111, 116, 119, 1, 11, 3],⟨areaIndex (0,5,7),true,(10993/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[89, 104, 8, 7, 131, 100, 99],⟨areaIndex (0,3,8),false,(365959/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(365959/500000)⟩, ⟨areaIndex (0,5,7),true,(10993/31250)⟩, ⟨areaIndex (2,3,4),false,(688941/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(80717/250000)⟩, ⟨areaIndex (2,4,5),true,(311059/1000000)⟩, ⟨areaIndex (0,4,5),true,(80717/250000)⟩,
   ⟨areaIndex (5,7,9),true,(3247/31250)⟩, ⟨areaIndex (0,7,9),true,(143851/1000000)⟩, ⟨areaIndex (2,4,8),true,(102317/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(57871/500000)⟩, ⟨areaIndex (0,5,8),true,(34217/250000)⟩, ⟨areaIndex (2,4,5),true,(310889/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[97, 105, 110, 112, 13, 5],⟨areaIndex (0,5,8),true,(68463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[98, 106, 111, 113, 123, 5],⟨areaIndex (2,5,8),true,(115769/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[130, 3, 113],⟨areaIndex (0,3,5),true,(33611/62500)⟩⟩, .regular ⟨.polynomial 15,[129, 2, 108],⟨areaIndex (0,4,5),true,(161463/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 2, 109],⟨areaIndex (2,4,5),true,(155543/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 110, 1, 115, 102],⟨areaIndex (0,5,8),true,(27411/200000)⟩⟩,
   .regular ⟨.polynomial 0,[128, 111, 1, 116, 103],⟨areaIndex (2,5,8),true,(115773/1000000)⟩⟩, .regular ⟨.polynomial 10,[139, 112, 129, 133, 10, 119, 107],⟨areaIndex (2,4,8),true,(102373/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[140, 14, 5, 124, 11, 116, 99],⟨areaIndex (0,7,9),true,(144159/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 111, 119, 0, 3, 117, 9],⟨areaIndex (5,7,9),true,(104063/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[136, 4, 115],⟨areaIndex (0,4,5),true,(64611/200000)⟩⟩, .regular ⟨.polynomial 2,[3, 4, 116],⟨areaIndex (2,4,5),true,(155573/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(155573/500000)⟩, ⟨areaIndex (0,4,5),true,(64611/200000)⟩, ⟨areaIndex (5,7,9),true,(104063/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(144159/1000000)⟩, ⟨areaIndex (2,4,8),true,(102373/1000000)⟩, ⟨areaIndex (2,5,8),true,(115773/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27411/200000)⟩, ⟨areaIndex (2,4,5),true,(155543/500000)⟩, ⟨areaIndex (0,4,5),true,(161463/500000)⟩,
   ⟨areaIndex (0,3,5),true,(33611/62500)⟩, ⟨areaIndex (2,5,8),true,(115769/1000000)⟩, ⟨areaIndex (0,5,8),true,(68463/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(64611/200000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(344427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 127, 132, 135, 1, 11, 3],⟨areaIndex (0,5,7),true,(352043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[105, 120, 8, 7, 147, 116, 115],⟨areaIndex (0,3,8),false,(731917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[113, 121, 126, 128, 13, 5],⟨areaIndex (0,5,8),true,(34269/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[114, 122, 127, 129, 139, 5],⟨areaIndex (2,5,8),true,(57891/500000)⟩⟩,
   .regular ⟨.polynomial 7,[146, 3, 129],⟨areaIndex (0,3,5),true,(538043/1000000)⟩⟩, .regular ⟨.polynomial 15,[145, 2, 124],⟨areaIndex (0,4,5),true,(80769/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 2, 125],⟨areaIndex (2,4,5),true,(62231/200000)⟩⟩, .regular ⟨.polynomial 9,[2, 126, 1, 131, 118],⟨areaIndex (0,5,8),true,(68561/500000)⟩⟩,
   .regular ⟨.polynomial 0,[144, 127, 1, 132, 119],⟨areaIndex (2,5,8),true,(14473/125000)⟩⟩, .regular ⟨.polynomial 10,[155, 128, 145, 149, 10, 135, 123],⟨areaIndex (2,4,8),true,(102393/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(102393/1000000)⟩, ⟨areaIndex (2,5,8),true,(14473/125000)⟩, ⟨areaIndex (0,5,8),true,(68561/500000)⟩,
   ⟨areaIndex (2,4,5),true,(62231/200000)⟩, ⟨areaIndex (0,4,5),true,(80769/250000)⟩, ⟨areaIndex (0,3,5),true,(538043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(57891/500000)⟩, ⟨areaIndex (0,5,8),true,(34269/250000)⟩, ⟨areaIndex (0,3,8),false,(731917/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(352043/1000000)⟩, ⟨areaIndex (2,3,4),false,(344427/500000)⟩, ⟨areaIndex (0,2,5),true,(64611/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[156, 14, 5, 140, 11, 132, 115],⟨areaIndex (0,7,9),true,(144269/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 127, 135, 0, 3, 133, 9],⟨areaIndex (5,7,9),true,(2603/25000)⟩⟩,
   .regular ⟨.polynomial 13,[152, 4, 131],⟨areaIndex (0,4,5),true,(161561/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 4, 132],⟨areaIndex (2,4,5),true,(311177/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(161561/500000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(688823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 143, 148, 151, 1, 11, 3],⟨areaIndex (0,5,7),true,(352139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[121, 136, 8, 7, 163, 132, 131],⟨areaIndex (0,3,8),false,(182979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[129, 137, 142, 144, 13, 5],⟨areaIndex (0,5,8),true,(137129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[130, 138, 143, 145, 155, 5],⟨areaIndex (2,5,8),true,(115787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[130, 8, 142, 145, 166, 5, 164],⟨areaIndex (0,2,7),true,(136811/1000000)⟩⟩, .regular ⟨.polynomial 7,[163, 4, 146],⟨areaIndex (0,3,5),true,(538139/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(538139/1000000)⟩, ⟨areaIndex (0,2,7),true,(136811/1000000)⟩, ⟨areaIndex (2,5,8),true,(115787/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137129/1000000)⟩, ⟨areaIndex (0,3,8),false,(182979/250000)⟩, ⟨areaIndex (0,5,7),true,(352139/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(688823/1000000)⟩, ⟨areaIndex (0,2,5),true,(161561/500000)⟩, ⟨areaIndex (2,4,5),true,(311177/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(161561/500000)⟩, ⟨areaIndex (5,7,9),true,(2603/25000)⟩, ⟨areaIndex (0,7,9),true,(144269/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[162, 3, 141],⟨areaIndex (0,4,5),true,(323129/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 3, 142],⟨areaIndex (2,4,5),true,(15559/50000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 143, 1, 148, 135],⟨areaIndex (0,5,8),true,(27429/200000)⟩⟩, .regular ⟨.polynomial 0,[161, 144, 1, 149, 136],⟨areaIndex (2,5,8),true,(28947/250000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 168, 146, 172, 158, 4, 141],⟨areaIndex (2,5,7),true,(168653/1000000)⟩⟩, .regular ⟨.polynomial 22,[173, 147, 5, 159, 12, 154, 132],⟨areaIndex (0,4,7),true,(100049/500000)⟩⟩,
   .regular ⟨.polynomial 10,[174, 147, 164, 168, 13, 154, 142],⟨areaIndex (2,4,8),true,(64/625)⟩⟩, .regular ⟨.polynomial 18,[175, 17, 7, 159, 14, 151, 134],⟨areaIndex (0,7,9),true,(36077/250000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 146, 154, 0, 5, 152, 12],⟨areaIndex (5,7,9),true,(5207/50000)⟩⟩, .regular ⟨.polynomial 23,[173, 3, 158],⟨areaIndex (0,3,4),true,(193049/500000)⟩⟩,
   .regular ⟨.polynomial 13,[172, 7, 151],⟨areaIndex (0,4,5),true,(64629/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 7, 152],⟨areaIndex (2,4,5),true,(77797/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(77797/250000)⟩, ⟨areaIndex (0,4,5),true,(64629/200000)⟩, ⟨areaIndex (0,3,4),true,(193049/500000)⟩,
   ⟨areaIndex (5,7,9),true,(5207/50000)⟩, ⟨areaIndex (0,7,9),true,(36077/250000)⟩, ⟨areaIndex (2,4,8),true,(64/625)⟩,
   ⟨areaIndex (0,4,7),true,(100049/500000)⟩, ⟨areaIndex (2,5,7),true,(168653/1000000)⟩, ⟨areaIndex (2,5,8),true,(28947/250000)⟩,
   ⟨areaIndex (0,5,8),true,(27429/200000)⟩, ⟨areaIndex (2,4,5),true,(15559/50000)⟩, ⟨areaIndex (0,4,5),true,(323129/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 3,[1],⟨areaIndex (0,2,5),true,(64629/200000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(172203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[149, 155, 11, 176, 15, 168, 9],⟨areaIndex (2,7,8),true,(53659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 164, 169, 172, 2, 15, 4],⟨areaIndex (0,5,7),true,(88043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[149, 157, 162, 164, 16, 5],⟨areaIndex (0,5,8),true,(34287/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[150, 158, 163, 165, 175, 5],⟨areaIndex (2,5,8),true,(115789/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[182, 2, 165],⟨areaIndex (0,3,5),true,(134543/250000)⟩⟩, .regular ⟨.polynomial 15,[181, 2, 160],⟨areaIndex (0,4,5),true,(80787/250000)⟩⟩,
   .regular ⟨.polynomial 24,[188, 0, 7, 10, 156],⟨areaIndex (0,2,4),true,(226207/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 162, 1, 167, 154],⟨areaIndex (0,5,8),true,(68577/500000)⟩⟩,
   .regular ⟨.polynomial 10,[190, 163, 180, 184, 9, 170, 158],⟨areaIndex (2,4,8),true,(51201/500000)⟩⟩, .regular ⟨.polynomial 11,[191, 163, 4, 8, 10, 168, 150],⟨areaIndex (0,7,8),true,(30291/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(30291/200000)⟩, ⟨areaIndex (2,4,8),true,(51201/500000)⟩, ⟨areaIndex (0,5,8),true,(68577/500000)⟩,
   ⟨areaIndex (0,2,4),true,(226207/1000000)⟩, ⟨areaIndex (0,4,5),true,(80787/250000)⟩, ⟨areaIndex (0,3,5),true,(134543/250000)⟩,
   ⟨areaIndex (2,5,8),true,(115789/1000000)⟩, ⟨areaIndex (0,5,8),true,(34287/250000)⟩, ⟨areaIndex (0,5,7),true,(88043/250000)⟩,
   ⟨areaIndex (2,7,8),true,(53659/500000)⟩, ⟨areaIndex (2,3,4),false,(172203/250000)⟩, ⟨areaIndex (0,2,5),true,(64629/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[192, 15, 5, 176, 11, 168, 151],⟨areaIndex (0,7,9),true,(144321/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 163, 171, 0, 3, 169, 29],⟨areaIndex (5,7,9),true,(104147/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[194, 165, 7, 177, 13, 169, 153],⟨areaIndex (0,8,9),true,(224131/1000000)⟩⟩, .regular ⟨.polynomial 13,[189, 5, 168],⟨areaIndex (0,4,5),true,(161577/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 10, 169],⟨areaIndex (2,4,5),true,(311191/1000000)⟩⟩, .regular ⟨.polynomial 20,[176, 173, 3],⟨areaIndex (3,5,9),true,(290147/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2],⟨areaIndex (0,2,5),true,(161577/500000)⟩⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (2,3,4),false,(688809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 181, 186, 189, 1, 13, 4],⟨areaIndex (0,5,7),true,(44023/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[166, 174, 179, 181, 201, 12, 2],⟨areaIndex (0,2,8),true,(969/4000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(969/4000)⟩, ⟨areaIndex (0,5,7),true,(44023/125000)⟩, ⟨areaIndex (2,3,4),false,(688809/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(161577/500000)⟩, ⟨areaIndex (3,5,9),true,(290147/1000000)⟩, ⟨areaIndex (2,4,5),true,(311191/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(161577/500000)⟩, ⟨areaIndex (0,8,9),true,(224131/1000000)⟩, ⟨areaIndex (5,7,9),true,(104147/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(144321/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(161577/500000)⟩,
   ⟨areaIndex (0,2,8),true,(969/4000)⟩, ⟨areaIndex (0,3,5),true,(134543/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(161577/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(44023/125000)⟩,
   ⟨areaIndex (0,5,8),true,(68577/500000)⟩, ⟨areaIndex (0,7,8),true,(30291/200000)⟩, ⟨areaIndex (0,7,9),true,(144321/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(224131/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(290147/1000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmStage0
