#!/usr/bin/env python3
"""Transcribe the scalar, coordinate, and weighted opposite-side terminals."""

from port_n10_opposite_geometry import ROOT, TARGET, HULL, LOWER_EDGES, can_check, closed_leaf_data, records, render_trace
from port_n10_two_lower_side import args, bracket, fact, flag, get, orientation, rational, tuple_indices, write
from port_n10_irrt_tables import bound_source, determinant, lean_list, polyadd, polynomial, polyscale, triangle_inside
from c1_iirtt_tables import Tables
from audit_c1_iirtt_lifted import rational_sqrt_floor
from n6_side_sources import SideSources
from audit_n6_birl import BIRLSources
from port_n10_opposite_weights import weight_terms, weighted_factors

def scalar_selection(family):
    """Route each terminal outside the direct geometric proofs to its arithmetic module."""
    charts = ROOT / f"n10/hand/N6_{family}_TABLES"
    for chart in sorted(p for p in charts.iterdir() if p.is_dir()):
        geometric = {name for name, *_ in closed_leaf_data(chart)}
        rows = records(chart / "tree.md")
        if family == "BIRL":
            geometric.update(name for name, tag, *_ in rows if tag == "geometry" and
                             ["geometry", ["sharp_projected_birl"]] in records(chart / f"{name}.md"))
        yield (family, chart.name), tuple(name for name, tag, *_ in rows
            if tag not in ("split", "coordinate_split") and name not in geometric)


SCALAR_PROOFS = dict(row for family in ("IIRL", "BIRL") for row in scalar_selection(family))


def scalar_namespace(domain, node):
    base = domain.removesuffix("good").removesuffix("lowx").removesuffix("lowy")
    region = domain.removeprefix(base)
    suffix = f"Region{region.capitalize()}." if region else ""
    return base, suffix+node.capitalize()


def endpoint(word, lower, value):
    return f"⟨{index_number(word)}, {flag(lower)}, {rational(value)}⟩"


def index_number(word):
    """The decimal index of the increasing triple in `ScalarAreas`."""
    a,b,c=sorted(map(int,args(word).split()))
    return 100*a+10*b+c


def placement_type(stage,mixed):
    region=stage.get("region")
    if region:
        assert mixed
        return f"MixedSigns.AB_EF.RegionalPlacement .{region}"
    return "MixedPlacement" if mixed else "UpperPlacement"


def step_fact(row):
    if row[0] in ("capacity","quad_capacity"):
        word, sg = row[4:6]
    elif row[0] == "box_sign":
        word, sg = row[1:3]
    elif row[0] == "central_line":
        word, sg = row[2]+row[-2], row[-1]
    else:
        word, sg = row[-2:]
    return fact(word,sg>0)


def trace_geometry(stage, first, second, mixed, current_box=None):
    steps = stage["steps"]
    packet = {"stage": (stage["boxRef"],stage["box"],stage["assign"]),
              "meshes": [[]], "steps": list(range(len(steps)))}
    assumptions = [fact(w,sg>0) for w,sg in stage["assign"].items()]
    facts = [step_fact(row) for row in reversed(steps)] + assumptions
    lines = [f"def facts : List SFact := {lean_list(facts)} ++ base",""]
    local_box = not current_box and any(r[0]=="box_sign" or
        (r[0] in ("capacity","quad_capacity") and not can_check(r) and r[-1][0] in ("box","quad_box")) for r in steps)
    available = current_box or ("coarseBox" if local_box else None)
    def emit_box(row, number):
        if row[0] in ("capacity","quad_capacity"):
            return box_capacity_step(row,number,available)
        _,word,sg,value,_ = row
        result = fact(word,sg>0)
        return [f"  have hf{number} : SFact.Holds W ({result}) := by",
                f"    apply Bracket.fact_intro {bracket(word)} {flag(sg>0)}",
                *box_sign_proof(word,sg,value,available,4)]
    extras = (f"    (hbox : {current_box}.Holds (coords a h b c e f X))",) if current_box else ()
    lines += render_trace("signs",packet,dict(enumerate(steps)),first,second,mixed,
                          "AllHold (SFact.Holds W) facts",extras,emit_box if available else None,
                          ["  have hbox := p.coarseBox_holds hP hQ"] if local_box else [],
                          placement_type(stage,mixed),compact_extremes=True)
    lines[2] = lines[2].replace("theorem signs_excluded","theorem signs_hold")
    lines.append(f"  exact ht{len(steps)}")
    return "\n".join(lines)


def seed_proof(row, known, current_box="coarseBox"):
    word, lower, value, witness = (row["triangle"], row["side"]=="lo", row["value"], row["witness"])
    sign = get(known,word)
    assert sign
    pol = flag(sign>0)
    if witness[0] == "cost":
        assert lower
        return (f"cost_seed p.domain hs {bracket(word)} {pol} {lean_list(args(w) for w in witness[1])} "
                f"{rational(value)} (by decide +kernel) (by decide) (by decide +kernel) "
                "(by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])")
    if witness[0] in ("box","box_min"):
        if lower:
            assert witness[0] == "box_min"
            from fractions import Fraction
            signed = bound_source(current_box,word,-sign,-Fraction(value)).replace("\n","\n        ")
            return (f"floor_seed hs {bracket(word)} {pol} {rational(value)} (by decide) (by decide +kernel) "
                    f"(by\n      have hh := {signed}\n"
                    "      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢\n"
                    "      linarith only [hh])")
        assert witness[0] == "box"
        signed = bound_source(current_box,word,sign,value).replace("\n","\n        ")
        return (f"cap_seed hs {bracket(word)} {pol} {rational(value)} (by decide) (by decide +kernel) "
                f"(by\n      have hh := {signed}\n"
                "      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢\n"
                "      exact hh)")
    assert witness[0] == "long_6" and not lower
    cyclic = ("AEF","BEF","ABE","ABF","CRS","CSH","CRH","RSH")
    index = next(i for i,t in enumerate(cyclic) if set(word)==set(t))
    projection = "2."*index+"1" if index<7 else ".".join(["2"]*7)
    return (f"cap_seed hs {bracket(word)} {pol} {rational(value)} (by decide) (by decide +kernel) "
            f"(by\n      have hh := p.long_triangle_caps.{projection}\n"
            "      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢\n"
            "      nlinarith only [hh])")


def relation_equation(row):
    kind, *data = row["witness"]
    if kind == "fan":
        outer, point = data
        a,b,c = outer
        p = point
        return f"Relation.fan {bracket(outer)} {args(p)}", [
            (1,[outer]),(-1,[a+b+p]),(-1,[b+c+p]),(-1,[c+a+p])]
    if kind == "affine_quad":
        word = data[0]
        a,b,c,d = word
        return f"Relation.affine ({tuple_indices(word)})", [
            (1,[a+b+c]),(1,[a+c+d]),(-1,[a+b+d]),(-1,[b+c+d])]
    if kind == "plu":
        word = data[0]
        a,b,c,d,e = word
        return f"Relation.plucker ⟨{tuple_indices(word)}⟩", [
            (1,[a+b+c,a+d+e]),(-1,[a+b+d,a+c+e]),(1,[a+b+e,a+c+d])]
    assert kind == "six"
    word = data[0]
    i,j,a,b,c,p = word
    return f"Relation.six {args(word)}", [
        (1,[a+b+c,i+j+p]),(-1,[p+b+c,i+j+a]),(-1,[a+p+c,i+j+b]),(-1,[a+b+p,i+j+c])]


def coefficient(terms, target, known):
    import math
    target = "".join(sorted(target))
    coeff = [c*math.prod(get(known,w) for w in ws) for c,ws in terms
             if target in ("".join(sorted(w)) for w in ws)]
    assert len(coeff)==1 and coeff[0]
    return coeff[0]


def equation_data(row, update, known):
    """Specialize an equality to the route's known signs and update direction."""
    from math import prod
    _,terms=relation_equation(row)
    sign=1 if (coefficient(terms,update["triangle"],known)>0)==(update["side"]=="lo") else -1
    numeric=[f"({rational(sign*c*prod(get(known,w) for w in words))},"
             f"{lean_list(str(index_number(w)) for w in words)})" for c,words in terms]
    return lean_list([lean_list(numeric)])


def area_term(word):
    return "sarea " + " ".join(f"(W {i})" for i in args(word).split())


def signed_constant_clause(key, coeffs, value, checks):
    terms = [f"({rational(value)},[])"] + [f"({rational(c)},[{bracket(w)}])" for w,c in coeffs]
    definition = f"def terms : SignedPoly := {lean_list(terms)}"
    proof = "signed_clause hs NAME.terms (by\n      " + "\n      ".join(checks) + ") (by decide +kernel)"
    return key, "[(terms.index facts).getD []]", definition, proof


def ear_word(k):
    return (HULL * 2)[k:k+3]


def ear_index(word):
    return next(k for k in range(8) if set(word)==set(ear_word(k)))


def relation_clause(row, update, known, current_box="coarseBox"):
    source,*witness = row["witness"]
    if source == "n6_order":
        order = {"ea":("BCE","ABC","1"),"he":("BCH","BCE","2.1"),
                 "fb":("AFH","ABH","2.2.1"),"cf":("ACH","AFH","2.2.2")}
        h,l,projection = order[witness[0]]
        return ("order_"+witness[0],
                f"[(terms.index facts).getD []]",
                f"def terms : SignedPoly := [(1,[{bracket(h)}]),(-1,[{bracket(l)}])]",
                f"signed_clause hs NAME.terms (by simpa [NAME.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] "
                f"using sub_nonneg.mpr p.anchor_orders.{projection}) (by decide +kernel)")
    if source == "support_pent":
        word = witness[0]
        sg = flag(get(known,word[:3])>0)
        payload = f"Relation.supportPent ({tuple_indices(word)}) {sg}"
        return ("pent_"+word, "[(rel.index facts true).getD []]",
                f"def rel : Relation := {payload}",
                f"support_pent_clause p.domain hs ({tuple_indices(word)}) {sg} "
                "(by decide +kernel) (by decide +kernel)")
    if source == "quad":
        quad,points = witness
        a,b,c,d = quad
        normal = {"".join(sorted(a+b+c)),"".join(sorted(a+c+d))}
        actual = set(row["rel"][1:3])
        alternate = actual!=normal
        assert not alternate or actual=={"".join(sorted(a+b+d)),"".join(sorted(b+c+d))}
        alt=flag(alternate)
        cards=lean_list(args(p) for p in points)
        parameters=f"({tuple_indices(quad)}) {cards} {alt}"
        return ("quad_"+quad+points+alt,"[(rel.index facts true).getD []]",
                f"def rel : Relation := Relation.quad {parameters}",
                f"quad_cost_clause p.domain hs {parameters} (by decide +kernel)")
    if source == "support_quad":
        quad,points,rate = witness
        mode = {"29/5":0, "1142/125":1, "299/31":2}[rate]
        sg = flag(get(known,quad[:3])>0)
        parameters = f"({tuple_indices(quad)}) {lean_list(args(p) for p in points)} {sg} {mode}"
        return ("quad_support_"+quad+points+str(mode),"[(rel.index facts true).getD []]",
                f"def rel : Relation := Relation.supportQuad {parameters}",
                f"support_quad_clause p.domain hs {parameters} (by decide +kernel) (by decide +kernel)")
    if source == "central_quad_cap":
        a,b = witness
        projection = "1" if a == "HCE" else "2"
        assert (a,b) in (("HCE","HEF"),("HCF","CEF"))
        return ("upper_"+a, "[(terms.index facts).getD []]",
                f"def terms : SignedPoly := [(1,[]),(-1,[{bracket(a)}]),(-1,[{bracket(b)}])]",
                "signed_clause hs NAME.terms (by\n"
                f"      have h := p.upper_area.{projection}\n"
                "      norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]\n"
                "      linarith only [h]) (by decide +kernel)")
    if source == "pentagon_initial":
        from fractions import Fraction
        hull, floors, gaps, gain = witness
        sg = flag(get(known,hull[:3])>0)
        rate = rational(row["rel"][-1])
        roots = " ".join(rational(data[-1]) for data in floors)
        premises = []
        for idx, (_,side,value,w,root) in enumerate(floors):
            ear = hull[idx:idx+3]
            assert side == "lo"
            proof = seed_proof(dict(triangle=ear,side=side,value=value,witness=w),known,current_box)
            premises.append(f"(square_floor hs {bracket(ear)} {sg} {rational(root)} {rational(value)} "
                            "(by decide) (by decide +kernel) (by norm_num) ("+proof+"))")
        payload = f"earSupportTerms ({tuple_indices(hull)}) {sg} {rate}"
        lemma="ear_support_clause"
        terminal=" (by decide +kernel)"
        if Fraction(gain)>0:
            a,b,_,d,e=hull
            targets=(a+b+e,a+b+d,a+d+e,b+d+e)
            index=next(i for i in (0,2) if Fraction(gaps[i][2])-Fraction(gaps[i+1][2])==Fraction(gain))
            method=[]
            for n in (index,index+1):
                word,side,value,wit=gaps[n]
                target=targets[n]
                assert set(target)==set(word)
                endpoint_proof=seed_proof(dict(triangle=word,side=side,value=value,witness=wit),known,current_box)
                endpoint_proof=endpoint_proof.replace("\n","\n          ")
                physical=f"areaVars W (areaIndex {bracket(target)})"
                inequality=(f"(({rational(value)}:ℚ):ℝ) ≤ {physical}" if side=='lo'
                            else f"{physical} ≤ (({rational(value)}:ℚ):ℝ)")
                name=f"hg{n}"
                method += [f"        have {name} := {endpoint_proof}",
                           f"        change {inequality} at {name}",
                           f"        rw [← signed_areaVars_index {bracket(target)} {sg} hs (by decide) (by decide +kernel)] at {name}"]
            if index==2:
                eval_area=lambda w:f"sgArea {sg} (Bracket.eval W {bracket(w)})"
                method += [f"        have he : {eval_area(targets[0])}-{eval_area(targets[1])} =",
                           f"            {eval_area(targets[2])}-{eval_area(targets[3])} := by",
                           "          norm_num [sgArea,Bracket.eval,sarea] <;> ring", "        rw [he]"]
            method += [f"        norm_num at hg{index} hg{index+1} ⊢",
                       f"        linarith only [hg{index},hg{index+1}]"]
            lemma="ear_support_gap_clause"
            roots+=f" {rational(gain)}"
            terminal=" (by norm_num) (by\n        intro _\n"+"\n".join(method)+") (by decide +kernel)"
        return ("ear_pent_"+hull, "[(terms.index facts).getD []]",
                f"def terms : SignedPoly := {payload}",
                f"{lemma} hs {args(hull)} {sg} {roots} {rate} "
                "(by decide +kernel) (by norm_num)\n      "+
                "\n      ".join(premises)+terminal)
    if source == "other_occupied_ear":
        hull, tri, point, other = witness
        assert hull == HULL and point in "PQ"
        i,j = ear_index(tri),ear_index(other)
        occupied = ear_word(i)
        target = ear_word(j)
        assert get(known,target)>0
        return signed_constant_clause("occupied_ear_"+str(i)+point+str(j),[(target,-1)],
              "249/1000",[
                  f"have hO := p.occupied_ear {i} {int(point=='Q')} (by decide) {triangle_inside(occupied,point)}",
                  f"have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 "
                  f"(i := {i}) (j := {j}) (by decide) hO",
                  f"change {area_term(target)} < 249/1000 at hcap",
                  "norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval]",
                  "linarith only [hcap]"])
    if source == "octagon_ear_sum":
        assert witness == [HULL]
        return signed_constant_clause("ear_sum",[(ear_word(i),-1) for i in range(8)],
              "1221/1000",[
                  "have hcap := p.sum_ear_areas_lt (p.interior 2).2.1 (p.interior 3).2.2.2",
                  "norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval,Fin.sum_univ_succ,earArea,octagonXY,",
                  "  vertices,sixConfig,nConfig] at hcap ⊢",
                  "linarith only [hcap]"])
    if source == "side_ear_order":
        upper,lower,part = {"right":("REF","CRE","1"),"left":("EFS","FSH","2")}[witness[0]]
        return signed_constant_clause("ear_order_"+witness[0],[(upper,1),(lower,-1)],0,[
                  f"have hcap := p.radial_depth.{part}",
                  f"have hside := (p.square {2 if part=='1' else 3}).2.{('1' if part=='1' else '2.2')}",
                  "norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]",
                  "linarith only [hcap,hside]"])
    if source == "side_spread":
        from fractions import Fraction
        hull,diagonal = witness
        a,b,c,d = hull
        x,y = diagonal
        offset = (hull.index(x)-1)%4
        order = hull[offset:]+hull[:offset]
        assert order[1::2]==diagonal
        i,j,k,l = map(HULL.index,order)
        ts = tuple_indices(order)
        diagonal_sides=[]
        for u,v in (order[1::2],order[::2]):
            s = flag(get(known,u+v+'P')>0)
            t = flag(get(known,u+v+'Q')>0)
            assert s!=t
            tp = f"(Bracket.read_sound (b := {bracket(u+v+'P')}) (sg := {s}) hs (by decide +kernel))"
            tq = f"(Bracket.read_sound (b := {bracket(u+v+'Q')}) (sg := {t}) hs (by decide +kernel))"
            diagonal_sides.append(f"({'mul_neg_of_pos_of_neg' if s=='true' else 'mul_neg_of_neg_of_pos'} {tp} {tq})")
        direction = get(known,diagonal+'P')
        rate = Fraction(row["rel"][2])
        ceiling_proof=[]
        if rate == 6*Fraction('93/1000'):
            project = {"ABEF":"1","CEFH":"2.1","CHRS":"2.2"}["".join(sorted(hull))]
            ceiling_proof += [f"have hu := p.spread_area_ceilings.{project}",
                              "have hS := hSpread.2 (by",
                              "  norm_num [quadArea,octagonXY,sarea] at hu ⊢",
                              "  nlinarith only [hu])"]
        else:
            assert rate == Fraction(29,5)*Fraction('93/1000')
            ceiling_proof += ["have hS := hSpread.1"]
        gap = area_term(y+'PQ')+'-'+area_term(x+'PQ')
        return signed_constant_clause("side_quad_"+hull+diagonal,[(a+b+c,1),(a+c+d,1),(x+'PQ',direction),(y+'PQ',-direction)],-rate,[
            f"have hSpread := p.quad_spread (i := {i}) (j := {j}) (k := {k}) (l := {l}) (by decide +kernel)",
            f"  (OneCorner.Pentagon.quadConvex_sound (a := {args(order[0])}) (b := {args(order[1])})",
            f"    (c := {args(order[2])}) (d := {args(order[3])}) hs (by decide +kernel))",
            *[f"  (OneCorner.Pentagon.quadInside_sound (a := {args(order[0])}) (b := {args(order[1])}) "
              f"(c := {args(order[2])}) (d := {args(order[3])}) (r := {pt}) hs (by decide +kernel))" for pt in (6,7)],
            *[f"  {h}" for h in diagonal_sides], *ceiling_proof,
            f"have hg := {'le_abs_self' if direction>0 else 'neg_le_abs'} ({gap})",
            "norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢",
            "nlinarith only [hS,hg]"])
    if source == "side_tri_spread":
        tri,isolate = witness
        assert set(tri) <= set(HULL) and len(tri)==3
        cyclic = orientation(tri,known)
        offset = cyclic.index(isolate)
        a,b,c = cyclic[offset:]+cyclic[:offset]
        i,j,k = map(HULL.index,a+b+c)
        hs = flag(get(known,"PQ"+a)>0)
        ho = flag(get(known,"PQ"+b)>0)
        assert hs != ho and get(known,"PQ"+b)==get(known,"PQ"+c)
        clause = "Or.inl" if hs=="true" else "Or.inr"
        reads = [f"Bracket.read_sound (b := {bracket('PQ'+v)}) (sg := {s}) hs (by decide +kernel)"
                 for v,s in zip((a,b,c),(hs,ho,ho))]
        tests = clause+" ⟨"+", ".join(reads)+"⟩"
        sign = "pos" if ho=="true" else "neg"
        hside = lambda w: f"0 < {area_term(w)}" if ho=="true" else f"{area_term(w)} < 0"
        terms = [(a+b+c,1),(b+"PQ",-get(known,b+"PQ")),(c+"PQ",-get(known,c+"PQ"))]
        return signed_constant_clause("triangle_spread_"+a+b+c,terms,"-10137/20000",[
            f"have hS := p.triangle_spread (i := {i}) (j := {j}) (k := {k}) (by decide) (by decide) (by decide)",
            f"  {triangle_inside(a+b+c,'P')} {triangle_inside(a+b+c,'Q')} ({tests})",
            f"change (109/20)*(93/1000:ℝ)+|{area_term('PQ'+b)}|+|{area_term('PQ'+c)}| ≤ {area_term(a+b+c)} at hS",
            f"have hb : {hside('PQ'+b)} := {reads[1]}",
            f"have hc : {hside('PQ'+c)} := {reads[2]}",
            f"rw [abs_of_{sign} hb,abs_of_{sign} hc] at hS",
            "norm_num [NAME.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢",
            f"rw [sarea_cycle (W {args(b)}) (W 6) (W 7),sarea_cycle (W {args(c)}) (W 6) (W 7)] at hS",
            "linarith only [hS]"])
    formula, terms = relation_equation(row)
    sg = flag((coefficient(terms,update["triangle"],known)>0) == (update["side"]=="lo"))
    return (formula+"_"+sg, f"[(rel.index facts {sg}).getD []]",
            f"def rel : Relation := {formula}",
            f"equation_clause hs NAME.rel {sg} (by decide) (by decide +kernel)")


def nearby_sources(area, terminal_refs=None):
    updates = {u["id"]:u for u in area["updates"]}
    used = set()
    def visit(ident):
        if ident in used:
            return
        used.add(ident)
        if ident in updates:
            for ref in updates[ident]["sources"]:
                visit(ref)
        else:
            assert ident in area["initial"]
    if terminal_refs is None:
        terminal_refs = [area["end"][edge] for edge in ("lower","upper")]
    for key in terminal_refs:
        visit(key)
    return ({key:value for key,value in area["initial"].items() if key in used},
            [u for u in area["updates"] if u["id"] in used])


def endpoint_source(area, word, side):
    value = area["final"][word][side]
    refs = {**area["initial"],**{r["id"]:r for r in area["updates"]}}
    return next(i for i,r in refs.items()
                if (r["triangle"],r["side"],r["value"])==(word,side,value))


def pent_coordinate_data(stage, name):
    from fractions import Fraction
    area = stage["area"]
    index = int(name.rsplit("_",1)[-1])
    relation = area["relations"][index]
    source,hull = relation["witness"]
    assert source=="support_pent"
    a,b,c,d,e = hull
    key = lambda word: "".join(sorted(word))
    ears = tuple(hull[i:i+3] for i in range(3))
    floors = tuple(Fraction(area["final"][key(w)]["lo"]) for w in ears)
    roots = tuple(rational_sqrt_floor(v) for v in floors)
    gaps = [(a+b+e,a+b+d),(a+d+e,b+d+e)]
    choose = max(gaps,key=lambda pair: Fraction(area["final"][key(pair[0])]["lo"])
                 - Fraction(area["final"][key(pair[1])]["hi"]))
    lower,upper = (Fraction(area["final"][key(w)][s]) for w,s in zip(choose,("lo","hi")))
    gap = max(Fraction(0),lower-upper)
    rate = sum(roots)**2+gap
    x,y,z = relation["rel"][1:4]
    assert (x,y,z)==tuple(map(key,(a+b+e,a+d+e,a+b+d)))
    return hull,ears,floors,roots,choose,lower,upper,gap,rate


def coordinate_refs(stage):
    area = stage["area"]
    coordinate = stage["coordinate"]
    trace = coordinate["trace"]
    names = dict.fromkeys(r["factor"] for r in trace)
    if coordinate["contradiction"] is not None:
        names[coordinate["contradiction"]["factor"]] = None
    return factor_refs(stage,names)


def factor_refs(stage,names):
    area=stage["area"]
    additional = set()
    for name in names:
        side,word = name.split("_",1)
        if name in RADIAL_FACTORS:
            ab,cd,_=RADIAL_FACTORS[name]
            additional.update(endpoint_source(area,"".join(sorted(w)),s)
                              for w,s in ((ab,"hi"),(cd,"lo")))
            continue
        if name in SPAN_FACTORS:
            ab,cd,_=SPAN_FACTORS[name]
            additional.add(endpoint_source(area,ab,"hi"))
            additional.update(endpoint_source(area,"".join(sorted("PQ"+v)),"lo") for v in cd)
            continue
        if (side in ("order","quad","linear","support","birl") or name in ("right_cost","left_cost","side_lower_sum","side_upper_sum")
                or name.startswith("side_ear") or side_invariant(name,stage["signs"]) is not None):
            continue
        if name.startswith("pent_hi"):
            rel = area["relations"][int(name.rsplit("_",1)[-1])]["rel"]
            side = "hi"
            word = rel[1 if name.startswith("pent_hiX") else 2]
            _,ears,_,_,pair,_,_,gap,_ = pent_coordinate_data(stage,name)
            additional.update(endpoint_source(area,"".join(sorted(w)),"lo") for w in ears)
            if gap:
                additional.update(endpoint_source(area,"".join(sorted(w)),s)
                                  for w,s in zip(pair,("lo","hi")))
        assert side in ("lo","hi")
        names[name] = endpoint_source(area,word,side)
    return names, additional


def box_sign_proof(word, sign, value, box, indent):
    pad=" "*indent
    bound = bound_source(box,word,-sign,value).replace("\n","\n"+pad+"  ")
    i,j,k=args(word).split()
    return [
        f"{pad}have hl := p.domain.abs_clearance (a := {i}) (b := {j}) (c := {k})",
        f"{pad}  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
        f"{pad}have hu := {bound}",
        f"{pad}exact orient_of_opposite_ceiling {flag(sign>0)} hl hu (by norm_num)"
    ]


def box_capacity_step(row, number, box):
    kind,hull,pts,point,out,sign,value,_=row
    accepted=flag(sign<0)
    a,b,c=args(out).split()
    close="< 0" if sign<0 else "0 <"
    actual=area_term(out)
    goal=f"{actual} {close}" if sign<0 else f"{close} {actual}"
    target=f"Bracket.fact {bracket(out)} {flag(sign>0)}"
    positive=f"Bracket.fact {bracket(out)} {accepted}"
    ps=lean_list(args(pt) for pt in pts+point)
    out_lines=[f"  have hf{number} : SFact.Holds W ({target}) := by",
               f"    apply Bracket.fact_intro {bracket(out)} {flag(sign>0)}",
               f"    change {goal}", "    by_contra! hn",
               f"    have hne := p.actual_noncollinear {a} {b} {c} (by decide) (by decide) (by decide)",
               f"    have hp : OrientHolds {accepted} (Bracket.eval W {bracket(out)}) :=",
               f"      lt_of_le_of_ne hn hne{'.symm' if sign<0 else ''}",
               f"    let ts := ({positive}) :: tb{number}",
               "    have hts : AllHold (SFact.Holds W) ts :=",
               f"      List.forall_mem_cons.mpr ⟨Bracket.fact_intro {bracket(out)} {accepted} hp,ht{number}⟩"]
    if kind=='capacity':
        bound=bound_source(box,hull,-sign,value).replace("\n","\n    ")
        out_lines += [f"    have hl := p.domain.triangle_checked (t := {bracket(hull)}) "
                      f"(sg := {accepted}) (ps := {ps}) hts (by decide +kernel)",
                      f"    have hu := {bound}"]
    else:
        assert sign==-1
        terms=polyadd(determinant(hull[:3]),determinant(hull[0]+hull[2:]))
        out_lines += [f"    have hl := p.domain.quad_checked (q := ({tuple_indices(hull)})) "
                      f"(ps := {ps}) hts (by decide +kernel)",
                      f"    have hu := Polynomial.le_of_corners {polynomial(terms)}",
                      f"      (by decide +kernel) {box}.lower {box}.upper (coords a h b c e f X)",
                      f"      {rational(value)} (fun i _ => hbox i) (by decide +kernel)"]
    out_lines += ["    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,",
                  "      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,",
                  "      vertices,sixConfig,nConfig,sarea] at hl hu",
                  "    nlinarith only [hl,hu]"]
    return out_lines


def render_box_terminal(next_stage, known, current_box="terminalBox"):
    terminal=next_stage["terminal"]
    if terminal[0]=="unsigned_box":
        _,word,upper,_,negative,_=terminal
        i,j,k=args(word).split()
        pos = bound_source(current_box,word,1,upper)
        neg = bound_source(current_box,word,-1,negative)
        return [f"  have hp := {pos}", f"  have hn := {neg}",
                f"  have hm := p.domain.abs_clearance (a := {i}) (b := {j}) (c := {k})",
                "    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)",
                f"  change (93/1000:ℝ) ≤ |{area_term(word)}| at hm",
                "  norm_num [vertices,sixConfig,nConfig] at hm hp hn",
                "  rw [le_abs] at hm",
                "  rcases hm with h | h <;> linarith only [h,hp,hn]",""]
    _,word,points,value,source=terminal
    assert terminal[0]=="area_cap" and points=="PQ" and source[0]=="box"
    assert set(word) <= set(HULL)
    positive=orientation(word,next_stage["signs"])
    a,b,c=positive
    i,j,k=(HULL.index(v) for v in positive)
    lines=[]
    for point in points:
        hs=[]
        for edge in (a+b,b+c,c+a):
            test=edge+point
            name="h"+test
            lines.append(f"  have {name} : 0 < {area_term(test)} := by")
            if get(known,test)>0:
                lines.append(f"    exact Bracket.read_sound (b := {bracket(test)}) (sg := true) hs (by decide +kernel)")
            else:
                row=next(row for row in next_stage["steps"] if row[0]=="box_sign" and set(row[1])==set(test))
                assert get(next_stage["signs"],test)>0
                lines += box_sign_proof(test,1,row[3],current_box,4)
            hs.append(name)
        lines.append(f"  have hin{point} : InTriangle (W {args(point)}) (V {i}) (V {j}) (V {k}) := ⟨"+", ".join(hs)+"⟩")
    pol=get(next_stage["signs"],word)
    lines += [f"  have hcost := p.two_triangle_cost (i := {i}) (j := {j}) (k := {k}) (by decide) (by decide) (by decide) hinP hinQ",
              f"  have hcap := {bound_source(current_box,word,pol,value)}",
              f"  change (347/500:ℝ) ≤ {area_term(positive)} at hcost",
              "  norm_num [vertices,sixConfig,nConfig,sarea] at hcost hcap",
              "  nlinarith only [hcost,hcap]",""]
    return lines


def coordinate_pent_clause(stage, name, stamp):
    hull,ears,floors,roots,pair,lower,upper,gap,rate=pent_coordinate_data(stage,name)
    known=stage["signs"]
    sg=flag(get(known,hull[:3])>0)
    definition=f"def terms : SignedPoly := earSupportTerms ({tuple_indices(hull)}) {sg} {rational(rate)}"
    proofs=[]
    ear_premises=[]
    for ear,floor,root in zip(ears,floors,roots):
        ep=endpoint(ear,True,floor)
        ear_premises.append(f"(square_floor hs {bracket(ear)} {sg} {rational(root)} {rational(floor)} "
                            f"(by decide) (by decide +kernel) (by norm_num) (hb ({ep}) (by decide +kernel)))")
    if gap:
        a,b,_,d,e=hull
        for label,word,lo,val in zip(("L","U"),pair,(True,False),(lower,upper)):
            ep=endpoint(word,lo,val)
            inequality=(f"(({rational(val)}:ℚ):ℝ) ≤ areaVars W (areaIndex {bracket(word)})" if lo
                        else f"areaVars W (areaIndex {bracket(word)}) ≤ (({rational(val)}:ℚ):ℝ)")
            proofs += [f"    have hg{label} := hb ({ep}) (by decide +kernel)",
                       f"    change {inequality} at hg{label}",
                       f"    rw [← signed_areaVars_index {bracket(word)} {sg} hs (by decide) (by decide +kernel)] at hg{label}"]
        if pair[0]!=a+b+e:
            proofs += [f"    have hgapEq : sgArea {sg} (Bracket.eval W {bracket(a+b+e)})-"
                       f"sgArea {sg} (Bracket.eval W {bracket(a+b+d)}) =",
                       f"        sgArea {sg} (Bracket.eval W {bracket(pair[0])})-"
                       f"sgArea {sg} (Bracket.eval W {bracket(pair[1])}) := by",
                       "      norm_num [sgArea,Bracket.eval,sarea] <;> ring"]
        proofs += [f"    have hgap : 0 < sgArea {sg} (Bracket.eval W {bracket(a+b+e)})-"
                   f"sgArea {sg} (Bracket.eval W {bracket(a+b+d)}) →",
                   f"        (({rational(gap)}:ℚ):ℝ) ≤ sgArea {sg} (Bracket.eval W {bracket(a+b+e)})-"
                   f"sgArea {sg} (Bracket.eval W {bracket(a+b+d)}) := by",
                   "      intro _",*(["      rw [hgapEq]"] if pair[0]!=a+b+e else []),
                   "      norm_num at hgL hgU ⊢", "      linarith only [hgL,hgU]"]
        method="ear_support_gap_clause"
        extra=f" {rational(gap)}"
        terminal=" (by norm_num) hgap (by decide +kernel)"
    else:
        method="ear_support_clause"
        extra=""
        terminal=" (by decide +kernel)"
    return definition, [*proofs,
        f"    have hr := {method} hs {args(hull)} {sg} "
        + " ".join(map(rational,roots)) + extra + f" {rational(rate)}",
        "      (by decide +kernel) (by norm_num)",
        *["      "+s for s in ear_premises[:-1]], "      "+ear_premises[-1]+terminal], rate


def side_invariant(name, known):
    fixed = {"side_ea": "p.projected_bounds.overlap_rational.1",
             "side_hw": "p.projected_bounds.overlap_rational.2.1",
             "side_fb": "p.projected_bounds.overlap_rational.2.2.1",
             "side_cj": "p.projected_bounds.overlap_rational.2.2.2",
             "side_lowp": "(p.lower_separation p.lowerP).1",
             "side_lowq": "(p.lower_separation p.lowerP).2",
             "side_lower_cost": "p.lower_support_cost",
             "side_right_depth": "p.depth_factors.1",
             "side_left_depth": "p.depth_factors.2"}
    if name in fixed:
        return fixed[name],[]
    read = lambda v: (f"(Bracket.read_sound (b := {bracket('PQ'+v)}) "
                      f"(sg := {flag(get(known,'PQ'+v)>0)}) hs (by decide +kernel))")
    if name in ("side_crossHA","side_crossBC"):
        axis = name[-2:]
        part = 1 if get(known,'PQ'+axis[0])>0 else 2
        assert get(known,'PQ'+axis[0])==-get(known,'PQ'+axis[1])
        return f"p.{axis.lower()}_separation.{part} "+" ".join(map(read,axis)),[]
    if name in ("side_sharpX","side_sharpY"):
        positive=get(known,'PQA')>0
        lemma="corner_separation" if positive else "corner_separation_reverse"
        part=1 if name[-1]=='X' else 2
        return f"(p.{lemma} "+" ".join(map(read,'ABEF'))+f").{part}",[]
    if name in ("side_right_actual","side_left_actual"):
        position=2 if name.startswith("side_right") else 3
        side,other=(".1",".2") if position==2 else (".2",".1")
        lower,upper=(".2.2.1",".2.1") if position==2 else (".1",".2.2.2")
        return f"p.depth_factors.{position-1}",[
            f"have hExtra := mul_nonneg (sub_nonneg.mpr (p.square {position}){upper}) (p.square {position}){lower}",
            f"change 0 ≤ (1-(X {position}){side})*(X {position}){other} at hExtra"]
    return None


RADIAL_FACTORS={"side_radial_r": ("REF","CRE",1), "side_radial_k": ("EFS","FSH",2)}
SPAN_FACTORS={"side_spanHA": ("AEH","HA",1), "side_spanBC": ("BCF","BC",2)}


def signed_bound(word, side, val, sg, label, state="hb", indent="    "):
    lower=side=="lo"
    ep=endpoint(word,lower,val)
    v=f"(({rational(val)}:ℚ):ℝ)"
    physical=f"areaVars W (areaIndex {bracket(word)})"
    inequality=f"{v} ≤ {physical}" if lower else f"{physical} ≤ {v}"
    return [indent+f"have {label} := {state} ({ep}) (by decide +kernel)",
            indent+f"change {inequality} at {label}",
            indent+f"rw [← signed_areaVars_index {bracket(word)} {sg} hs (by decide) (by decide +kernel)] at {label}"]


def render_factors(stage, names, placement, current_box):
    from fractions import Fraction
    area = stage["area"]
    known=stage["signs"]
    refs={**area["initial"],**{u["id"]:u for u in area["updates"]}}
    factors={}
    definitions=[]
    proofs=[]
    region=stage.get("region")
    side_sources=None
    if any(name.startswith(("side_","birl_")) for name in names):
        side_sources=BIRLSources(region,stage) if region else SideSources(stage,lower=placement!="UpperPlacement")
    for i,(name,ident) in enumerate(names.items()):
        if name.startswith("birl_cut_"):
            assert region
            axis=name[-1]
            if axis=='y':
                assert region!='lowx'
            proof="p.order" if region=="lowx" else "p.order.1" if axis=='x' else "p.order.2"
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(side_sources[name])}")
            proofs += [f"  · have he := {proof}",f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]",
                       "    linarith only [he]"]
            continue
        if name in SPAN_FACTORS:
            span,contacts,component=SPAN_FACTORS[name]
            first,second=contacts
            source=stage["area"]["final"]
            ceiling=source[span]["hi"]
            keys=["".join(sorted("PQ"+v)) for v in contacts]
            positive=get(known,"PQ"+first)>0
            actual_span="h-a" if component==1 else "c-b"
            pair=(1,0) if positive else (0,1)
            arguments="a h" if component==1 else "b c"
            displacement=f"(X {pair[0]}).{component}-(X {pair[1]}).{component}"
            lower=[source[k]["lo"] for k in keys]
            reason,_=side_invariant("side_cross"+contacts,known)
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(side_sources[name])}")
            proofs += [f"  · have hd := {reason}",
                       f"    have hp : 0 ≤ {displacement} := by linarith only [hd]",
                       *signed_bound(span,"hi",ceiling,"true","hu"),
                       *signed_bound("PQ"+first,"lo",lower[0],flag(positive),"hl"),
                       *signed_bound("PQ"+second,"lo",lower[1],flag(not positive),"hr"),
                       f"    have hbnd : {actual_span} ≤ (({rational(ceiling)}:ℚ):ℝ) := by",
                       "      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢",
                       "      linarith only [hu]",
                       f"    have he := {contacts.lower()}_line_difference {arguments} (X 0) (X 1)",
                       "    have hm := mul_le_mul_of_nonneg_right hbnd hp",f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,",
                       "      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢",
                       "    nlinarith only [hl,hr,he,hm]"]
            continue
        if name in ("side_lower_sum","side_upper_sum"):
            assert placement!="UpperPlacement"
            bound=rational(max(Fraction(stage["box"][j][1]) for j in (2,5)))
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(side_sources[name])}")
            start="  · "
            for coord,axis in (("h",5),("c",2)):
                proofs += [start+f"have h{coord} : {coord} ≤ ({bound} : ℝ) := by",
                           f"      have hbnd := (hbox {axis}).2",
                           f"      norm_num [Box.upper,{current_box},coords,physical] at hbnd",
                           "      linarith only [hbnd]"]
                start="    "
            proofs += [f"    have he := (p.sum_separation hh hc).{1 if name=='side_lower_sum' else 2}",
                       f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢",
                       "    linarith only [he]"]
            continue
        if name in RADIAL_FACTORS:
            upper,lower,part=RADIAL_FACTORS[name]
            u,l=(stage["area"]["final"]["".join(sorted(w))][s]
                 for w,s in ((upper,"hi"),(lower,"lo")))
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(side_sources[name])}")
            proofs += [f"  · have he := p.radial_depth.{part}",
                       *signed_bound(upper,"hi",u,"true","hu"),
                       *signed_bound(lower,"lo",l,"true","hl"), f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,",
                       "      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢",
                       "    nlinarith only [he,hu,hl]"]
            continue
        side=side_invariant(name,known)
        if side is not None:
            reason,extra=side
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(side_sources[name])}")
            proofs += [f"  · have he := {reason}",*["    "+s for s in extra],f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢",
                       f"    nlinarith only [he{',hExtra' if extra else ''}]"]
            continue
        if name.startswith("side_ear"):
            index=int(name.removeprefix("side_ear"))
            def axis(j):
                return {(j,):1}
            def sub(x,y):
                return polyadd(x,polyscale(y,-1))
            from port_n10_irrt_tables import polymul
            a,b,c,e,f,h,_,_,_,_,_,w,j,_ = map(axis,range(14))
            one = {():1}
            J,L,R,T = sub(c,b),sub(h,a),sub(e,w),sub(f,j)
            left,right,premise = ((a,J,"t2"),(w,J,"t3"),(sub(one,c),R,"t4"),
                (sub(one,f),R,"t5"),(sub(one,e),T,"t6"),(sub(one,h),T,"t7"),
                (j,L,"t8"),(b,L,"t1"))[index]
            terms = polyadd(polymul(left,right),{():-Fraction("93/1000")})
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := {polynomial(terms)}")
            proofs += [f"  · have he := p.projected_budgets.2.{premise}",
                       f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]",
                       "    change (93/1000:ℝ) ≤ _ at he",
                       "    nlinarith only [he]"]
            continue
        if name.startswith("order_"):
            orders = {"order_ea":(3,0,"p.anchors.2.2.2.2.2.2.1"),
                      "order_he":(5,3,"p.anchors.2.2.2.2.2.2.2.1"),
                      "order_fb":(4,1,"p.anchors.2.2.2.2.2.2.2.2.1"),
                      "order_cf":(2,4,"p.anchors.2.2.2.2.2.2.2.2.2"),
                      "order_fe":(4,3,"p.contact_order")}
            hi,lo,reason=orders[name]
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := [(1,[{hi}]),(-1,[{lo}])]")
            proofs += [f"  · have he := {reason}",
                       f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]",
                       "    linarith only [he]"]
            continue
        if name in ("right_cost","left_cost"):
            left=name=="left_cost"
            pos,sub=(4,0) if left else (3,1)
            factors[name]=i
            definitions.append(f"def factor{i} : Polynomial := [(1,[{pos}]),(-1,[{pos},{sub}]),(-93/250,[])]")
            proofs += [f"  · have he := p.simple_cap_costs.{2 if left else 1}",
                       f"    unfold factor{i}",
                       "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]",
                       "    nlinarith only [he]"]
            continue
        if name.startswith(("quad_","linear_","pent_hi","support_")):
            source=area["relations"][int(name.rsplit("_",1)[-1])]
            rel=source["rel"]
            stamp=f"CoordinateRelation{i}"
            if name.startswith("pent_hi"):
                definition,proof,rate=coordinate_pent_clause(stage,name,stamp)
                proofs += ["  ·"+proof[0][3:],*proof[1:]]
            else:
                _,_,definition,proof=relation_clause(source,{},known)
                proofs += [f"  · have hr := {proof.replace('NAME',stamp)}"]
            definitions += [f"namespace {stamp}",definition,f"end {stamp}"]
            raw=f"{stamp}.rel.terms" if definition.startswith("def rel") else f"{stamp}.terms"
            if definition.startswith("def rel"):
                proofs += [f"    change Clause.Holds (areaVars W) [({stamp}.rel.index facts true).getD []] at hr",
                           f"    have hel : ({stamp}.rel.index facts true).getD [] = "
                           f"({raw}.index facts).getD [] := by decide +kernel",
                           "    rw [hel] at hr"]
            proofs += [f"    have hrel := nonneg_of_index_clause (p := {raw}) hs (by decide +kernel) hr"]
            factors[name]=i
            if rel[0]=="quad":
                _,x,y,cap=rel
                terms=polyadd(determinant(x,get(known,x)),determinant(y,get(known,y)),{():-Fraction(cap)})
                extra=""
            elif rel[0]=="linear":
                _,coeff,value=rel
                terms=polyadd(*(determinant(w,c*get(known,w)) for w,c in coeff.items()),{():-Fraction(value)})
                extra=""
            elif name.startswith("support_"):
                from port_n10_irrt_tables import polymul
                _,x,y,z,rate=rel
                px,py,pz=(determinant(w,get(known,w)) for w in (x,y,z))
                terms=polyadd(polymul(px,py),polyscale(px,-Fraction(rate)),polyscale(pz,Fraction(rate)))
                extra=""
            else:
                _,x,y,z,_=rel
                bx,by=(x,y) if name.startswith("pent_hiX") else (y,x)
                value=refs[ident]["value"]
                assert refs[ident]["triangle"]==bx and refs[ident]["side"]=="hi"
                px,py=(flag(get(known,w)>0) for w in (bx,by))
                ep=endpoint(bx,False,value)
                terms=polyadd(polyscale(determinant(by,get(known,by)),Fraction(value)),
                              polyscale(determinant(x,get(known,x)),-Fraction(rate)),
                              polyscale(determinant(z,get(known,z)),Fraction(rate)))
                proofs += [f"    have hU := hb ({ep}) (by decide +kernel)",
                           f"    have hX := signed_areaVars_index {bracket(bx)} {px} hs (by decide) (by decide +kernel)",
                           f"    change areaVars W (areaIndex {bracket(bx)}) ≤ (({rational(value)}:ℚ):ℝ) at hU",
                           "    rw [← hX] at hU",
                           f"    have hY : OrientHolds {py} (Bracket.eval W {bracket(by)}) :=",
                           f"      Bracket.read_sound (b := {bracket(by)}) (sg := {py}) hs (by decide +kernel)",
                           f"    have hy : 0 ≤ sgArea {py} (Bracket.eval W {bracket(by)}) := by",
                           "      rw [sgArea_eq_abs hY]; exact abs_nonneg _",
                           "    have hM := mul_le_mul_of_nonneg_right hU hy"]
                extra=",hM"
            definitions.append(f"def factor{i} : Polynomial := {polynomial(terms)}")
            proofs += [f"    unfold factor{i}",
                       f"    norm_num [{stamp}.rel,{stamp}.terms,Relation.terms,SignedPoly.evaluate,".replace(
                           f"{stamp}.terms," if definition.startswith("def rel") else f"{stamp}.rel,",""),
                       "      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,",
                       "      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,",
                       f"      vertices,sixConfig,nConfig,sarea] at hrel{extra.replace(',', ' ')} ⊢",
                       f"    nlinarith only [hrel{extra}]"]
            continue
        record=refs[ident]
        word,side,value=(record[k] for k in ("triangle","side","value"))
        polarity=get(known,word)
        lo=side=="lo"
        ep=endpoint(word,lo,value)
        if lo:
            terms=polyadd(determinant(word,polarity),{():-Fraction(value)})
        else:
            terms=polyadd(determinant(word,-polarity),{():Fraction(value)})
        factors[name]=i
        definitions.append(f"def factor{i} : Polynomial := {polynomial(terms)}")
        proofs += [f"  · have he := hb ({ep}) (by decide +kernel)",
                   f"    have hsg := signed_areaVars_index {bracket(word)} {flag(polarity>0)} hs "
                   "(by decide) (by decide +kernel)",
                   (f"    change (({rational(value)}:ℚ):ℝ) ≤ areaVars W (areaIndex {bracket(word)}) at he"
                    if lo else
                    f"    change areaVars W (areaIndex {bracket(word)}) ≤ (({rational(value)}:ℚ):ℝ) at he"),
                   "    rw [← hsg] at he",
                   f"    unfold factor{i}",
                   "    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,",
                   "      vertices,sixConfig,nConfig,sarea] at he ⊢",
                   "    nlinarith only [he]"]
    return definitions,proofs,factors


def render_coordinate(stage, names, state, placement, next_stage, current_box):
    from fractions import Fraction
    coord=stage["coordinate"]
    box=current_box or "coarseBox"
    needs_box=any(n in names for n in ("side_lower_sum","side_upper_sum"))
    box_param=f" (hbox : {box}.Holds (coords a h b c e f X))" if needs_box else ""
    box_use=" hbox" if needs_box else ""
    definitions,proofs,factors=render_factors(stage,names,placement,box)
    cuts=[]
    cursor=[list(pair) for pair in stage["box"]]
    for record in coord["trace"]:
        old,new=record["old"],record["new"]
        index=factors[record["factor"]]
        assert list(map(Fraction,cursor[record["target"]])) == list(map(Fraction,old))
        for n in range(2):
            if old[n]!=new[n]:
                cursor[record["target"]][n]=new[n]
                cut=f"⟨{index},{record['target']},{flag(n==0)},{rational(new[n])}⟩"
                box = lean_list(f"({rational(l)},{rational(u)})" for l,u in cursor)
                cuts.append((cut,box))
    assert [tuple(map(Fraction,pair)) for pair in cursor]==[
        tuple(map(Fraction,pair)) for pair in zip(coord["low"],coord["high"])]
    bound=lean_list(f"({rational(l)},{rational(u)})" for l,u in zip(coord["low"],coord["high"]))
    pvar = "p" if any(ref is None for ref in names.values()) else "_p"
    orbit = "p.lower_in_radial_octagon p.upper_in_radial_octagon" if placement != "UpperPlacement" else (
        "(p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)")
    out=[*definitions,"",
         f"def coordinateFactors : List Polynomial := {lean_list(f'factor{i}' for i in range(len(factors)))}",
         f"theorem coordinateFactors_hold ({pvar} : {placement} a h b c e f X){box_param}",
         f"    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ {state}, e.Holds (areaVars W)) :",
         "    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by",
         "  simp only [coordinateFactors,List.forall_mem_cons]",
         "  refine ⟨"+", ".join(['?_']*len(factors))+",List.forall_mem_nil _⟩",
         *proofs,"", f"def terminalBox : Box := {bound}",""]
    prior = current_box or "coarseBox"
    input_box = f" (hbox : {current_box}.Holds (coords a h b c e f X))" if current_box else ""
    initial_box = [] if current_box else [f"  have hbox := p.coarseBox_holds {orbit}"]
    replay = []
    for i,start in enumerate(range(0,len(cuts),8)):
        group=cuts[start:start+8]
        nm=f"cutGroup{i}"
        last = "terminalBox" if start+8 >= len(cuts) else f"box{i}"
        if last != "terminalBox":
            out.append(f"def {last} : Box := {group[-1][1]}")
        out += [f"def {nm} : List Cut := {lean_list(c for c,_ in group)}",
                f"theorem cutCheck{i} : refineBox coordinateFactors {prior} {nm} = some {last} := by",
                "  decide +kernel",""]
        replay.append(f"  have hbox := refineBox_sound hbox hf cutCheck{i}")
        prior = last
    out += [
         f"theorem coordinate_bounds (p : {placement} a h b c e f X){input_box}",
         f"    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ {state}, e.Holds (areaVars W)) :",
         "    terminalBox.Holds (coords a h b c e f X) := by",
         *initial_box,f"  have hf := coordinateFactors_hold p{box_use} hs hb",
         *replay,
         "  exact hbox",""]
    if next_stage is not None and next_stage["terminal"] is None:
        return out
    out += [
         f"theorem coordinate_false (p : {placement} a h b c e f X){input_box}",
         f"    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ {state}, e.Holds (areaVars W)) : False := by",
         *([*initial_box, f"  have hf := coordinateFactors_hold p{box_use} hs hb"] if coord["contradiction"] is not None else []),
         f"  have hbox := coordinate_bounds p{' hbox' if current_box else ''} hs hb"]
    if coord["contradiction"] is not None:
        target=f"factor{factors[coord['contradiction']['factor']]}"
        out += [f"  exact {target}.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper",
                "    (coords a h b c e f X) (fun i _ => hbox i)",
                f"    (hf {target} (by simp [coordinateFactors])) (by decide +kernel)",""]
    else:
        out += render_box_terminal(next_stage,known)
    return out


def render_weighted(stage, plan, names, state, placement, current_box):
    source,sums=plan
    definitions,proofs,factors=render_factors(stage,names,placement,current_box or "coarseBox")
    extra_def,extra_pf,weights,count=weighted_factors(stage,source,sums,factors)
    box=current_box or "coarseBox"
    proofs += [line.replace("@CURRENT_BOX@",box) for line in extra_pf]
    bvar="hbox" if any("hbox" in line for line in proofs) else "_hbox"
    ps=lean_list(f"factor{i}" for i in range(count))
    terms=lean_list(weights)
    atoms=lean_list(f".physical {i}" for i in range(count))
    return [*definitions,*extra_def,"",f"def weightedFactors : List Polynomial := {ps}",
            f"def weightedCombination : Combination := ⟨{atoms}, {terms}⟩",
            f"theorem weightedCheck : weightedCombination.check weightedFactors {box} = true := by",
            "  decide +kernel", "",
            f"theorem weighted_false (p : {placement} a h b c e f X) ({bvar} : {box}.Holds (coords a h b c e f X))",
            f"    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ {state}, e.Holds (areaVars W)) : False := by",
            f"  apply Combination.false_of_check (b := {box}) {bvar} ?_ weightedCheck",
            "  simp only [weightedFactors,List.forall_mem_cons]",
            "  refine ⟨"+", ".join(['?_']*count)+",List.forall_mem_nil _⟩",
            *proofs,""]


def render_scalar(stage, first, second, mixed, next_stage=None, current_box=None, lift=None):
    from fractions import Fraction
    area = stage["area"]
    known = stage["signs"]
    names,extra=coordinate_refs(stage) if "coordinate" in stage and not lift else (None,set())
    plan=weight_terms(stage,lift,mixed) if lift else None
    if plan:
        names=dict.fromkeys(atom[1] for _,atoms in plan[1] for atom in atoms if atom[0]=="factor")
        names,extra=factor_refs(stage,names)
    ending=area["end"] and area["end"].get("kind")
    bary_zero=ending=="bary_zero"
    bary_budget=ending=="bary_budget"
    required=({r for r in names.values() if r is not None} | extra) if names is not None else (
        area["end"]["sources"] if ending else None)
    initial, updates = nearby_sources(area,required)
    prior = list(initial)
    seeds = [endpoint(v["triangle"],v["side"]=="lo",v["value"]) for v in initial.values()]
    seed_proofs = [seed_proof(v,known,current_box or "coarseBox") for v in initial.values()]
    placement = placement_type(stage,mixed)
    orbit = "p.lower_in_radial_octagon p.upper_in_radial_octagon" if mixed else (
        "(p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)")
    box_arg=f"(hbox : {current_box}.Holds (coords a h b c e f X)) " if current_box else ""
    box_use=" hbox" if current_box else ""
    seed_box=any("hbox" in proof for proof in seed_proofs)
    box_local=[f"  have hbox := p.coarseBox_holds {orbit}"] if seed_box and not current_box else []
    p_seed="p" if box_local or any("p." in proof for proof in seed_proofs) else "_p"
    seed_arg=box_arg if seed_box else box_arg.replace("hbox :","_hbox :")

    def hold_proofs(label,proofs):
        if not proofs:
            return [f"  exact List.forall_mem_nil _",""]
        return [f"  simp only [{label},List.forall_mem_cons]",
                "  exact ⟨"+",\n    ".join([*proofs,"List.forall_mem_nil _"])+"⟩",""]

    blocks = [f"def seeds : List Endpoint := {lean_list(reversed(seeds))}",
              f"theorem seeds_hold ({p_seed} : {placement} a h b c e f X) {seed_arg}"
              f"({'hs' if seed_proofs else '_hs'} : AllHold (SFact.Holds W) facts) :",
              "    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by",
              *box_local,*hold_proofs('seeds',list(reversed(seed_proofs)))]
    rels = {}
    proof_rels = []
    parsed_steps = []
    for u in updates:
        item = area["relations"][u["relation"]]
        low = u["side"]=="lo"
        word = u["triangle"]
        ident = u["id"]
        if u["rule"] in ("bary_hi","bary_lo"):
            _,tri,point,line = item["witness"]
            tri = orientation(tri,known)
            pos = flag((get(known,line+point)>0) == (not low))
            rule = f".barycentric ⟨{bracket(tri)}, {args(point)}, {tuple_indices(line)}, {pos}⟩"
        else:
            key, expression, definition, proof = relation_clause(item,u,known,current_box or "coarseBox")
            if key not in rels:
                k = len(rels)
                rels[key] = k
                blocks += [f"namespace C{k}",definition]
                if item["witness"][0] in ("fan","affine_quad","plu","six"):
                    concrete=equation_data(item,u,known)
                    # Check the literal once, outside the repeated interval replay.
                    blocks += [f"def clause : Clause := {concrete}",
                               f"theorem index_eq : ({expression} : Clause) = clause := by decide +kernel"]
                    proof=f"(by rw [← C{k}.index_eq]; exact {proof})"
                else:
                    blocks.append(f"def clause : Clause := {expression}")
                blocks += [f"end C{k}",""]
                proof_rels.append(proof.replace("NAME",f"C{k}"))
            rule = f".polynomial {rels[key]}"
        out = endpoint(word,low,u["value"])
        parsed_steps.append((rule,u["sources"],out,ident))
    clauses = lean_list(f"C{i}.clause" for i in range(len(rels)))
    has_box = any("hbox" in proof for proof in proof_rels)
    pvar = "p" if has_box or any("p." in proof for proof in proof_rels) else "_p"
    box_local = [f"  have hbox := p.coarseBox_holds {orbit}"] if has_box and not current_box else []
    clause_box = box_arg if has_box else ""
    clause_use = box_use if has_box else ""
    blocks += [f"def clauses : List Clause := {clauses}",
               f"theorem clauses_hold ({pvar} : {placement} a h b c e f X) {clause_box}"
               f"({'hs' if proof_rels else '_hs'} : AllHold (SFact.Holds W) facts) :",
               "    ∀ c ∈ clauses, c.Holds (areaVars W) := by",
               *box_local,*hold_proofs('clauses',proof_rels)]
    old="seeds"
    checks=[]
    chunks = [parsed_steps[start:start+8] for start in range(0,len(parsed_steps),8)]
    endpoint_text = {**dict(zip(initial,seeds)),**{row[3]:row[2] for row in parsed_steps}}
    terminal_refs = set(required) if required is not None else {area['end']['lower'],area['end']['upper']}
    for_current = [set(terminal_refs) for _ in chunks]
    remaining=set(terminal_refs)
    # Only endpoints referenced by this or later chunks can affect the result.
    for i in reversed(range(len(chunks))):
        remaining.update(ref for _,sources,_,_ in chunks[i] for ref in sources)
        for_current[i].update(remaining)
    for i, segment in enumerate(chunks):
        state=f"state{i}"
        steps=f"steps{i}"
        last = 'hb' if i==0 else 'hstate'+str(i-1)
        kept=[ident for ident in prior if ident in for_current[i]]
        if len(prior)-len(kept)>=32:
            seed=f"kept{i}"
            refs=lean_list(str(len(prior)-1-prior.index(ident)) for ident in reversed(kept))
            blocks += [f"def {seed} : List Endpoint := {lean_list(endpoint_text[v] for v in reversed(kept))}",
                       f"theorem retainChecked{i} : references {old} {refs} = some {seed} := by decide +kernel",""]
            checks += [f"  have hkept{i} := retain_endpoints {last} retainChecked{i}"]
            old=seed
            last=f"hkept{i}"
            prior=kept
        rows=[]
        for rule,sources,out,ident in segment:
            refs=lean_list(str(len(prior)-1-prior.index(v)) for v in sources)
            rows.append(f"⟨{rule}, {refs}, {out}⟩")
            prior.append(ident)
        blocks += [f"def {steps} : List Step := {lean_list(rows)}",
                   f"def {state} : List Endpoint := {lean_list(row[2] for row in reversed(segment))} ++ {old}",
                   f"theorem checked{i} : replayWithCorners facts clauses {old} {steps} = some {state} := by",
                   "  decide +kernel",""]
        checks.append(f"  have hstate{i} := replayWithCorners_sound hs hx hr {last} checked{i}")
        old=state
    binders = [f"    (h{w} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(w)}))"
               for w,sg in stage["assign"].items()]
    if plan:
        blocks += render_weighted(stage,plan,names,old,placement,current_box)
    elif names is not None:
        blocks += render_coordinate(stage,names,old,placement,next_stage,current_box)
    if bary_zero:
        end=area["end"]
        relation=area["relations"][end["relation"]]
        _,tri,point,line=relation["witness"]
        assert point in line
        hi=end["side"]=="hi"
        word,coefficient=next(factor for factor in relation["rel"][2] if factor)
        vertex=next(v for v in word if v not in line)
        direction=coefficient*get(known,line+vertex)
        positive=flag((direction>0)==hi)
        tri=orientation(tri,known)
        refs={**initial,**{u["id"]:u for u in updates}}
        selected=[refs[key] for key in end["sources"]]
        records=[endpoint(r["triangle"],r["side"]=="lo",r["value"]) for r in selected]
        value=rational(Fraction(end["value"])*(1 if hi else -1))
        blocks += [f"def zeroSources : List Endpoint := {lean_list(records)}",
                   f"def zeroTest : BaryTest := ⟨{bracket(tri)},{args(point)},{tuple_indices(line)},{positive}⟩",
                   "theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = "
                   f"some {value} := by decide +kernel",""]
    params = [f"    (hc : Crossings V (X 0) (X 1) {first} {second})",
              *([f"    {box_arg.strip()}"] if current_box else []),*binders]
    finish_box=next_stage is not None and next_stage["terminal"] is None
    conclusion="terminalBox.Holds (coords a h b c e f X)" if finish_box else "False"
    theorem="phaseOne_box" if finish_box else "excluded"
    blocks += [f"theorem {theorem} (p : {placement} a h b c e f X)",
               *params[:-1],params[-1]+f" : {conclusion} := by",
               f"  have hs := signs_hold p hc{box_use} "+" ".join("h"+w for w in stage["assign"]),
               "  have hx := p.domain.area_vars",
               f"  have hr := clauses_hold p{clause_use} hs",
               f"  have hb := seeds_hold p{box_use} hs",*checks]
    last_state=f"hstate{len(chunks)-1}" if chunks else "hb"
    if plan:
        if not current_box:
            blocks += [f"  have hbox := p.coarseBox_holds {orbit}"]
        blocks += [f"  exact weighted_false p hbox hs {last_state}",""]
        return "\n".join(blocks)
    if names is not None:
        result="coordinate_bounds" if finish_box else "coordinate_false"
        blocks += [f"  exact {result} p{box_use} hs {last_state}",""]
        return "\n".join(blocks)
    if bary_zero:
        zero_areas = "sarea_self₁₃" if line[0]==point else "sarea_self₂₃"
        blocks += ["  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by",
                   "    simp only [zeroSources,List.forall_mem_cons]",
                   "    exact ⟨"+", ".join([*(f"{last_state} ({r}) (by decide +kernel)" for r in records),
                                               "List.forall_mem_nil _"])+"⟩",
                   "  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked",
                   f"  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,{zero_areas}] at hh",""]
        return "\n".join(blocks)
    if bary_budget:
        out=area["end"]
        lookup={**initial,**{u["id"]:u for u in updates}}
        for i,key in enumerate(out["sources"]):
            r=lookup[key]
            word=r['triangle']
            sg=flag(get(known,word)>0)
            value=rational(r['value'])
            side=r['side']=='lo'
            physical=f"areaVars W (areaIndex {bracket(word)})"
            inequality=(f"(({value}:ℚ):ℝ) ≤ {physical}" if side else f"{physical} ≤ (({value}:ℚ):ℝ)")
            ep=endpoint(word,side,r['value'])
            blocks += [f"  have hy{i} := {last_state} ({ep}) (by decide +kernel)",
                       f"  change {inequality} at hy{i}",
                       f"  rw [← signed_areaVars_index {bracket(word)} {sg} hs (by decide) (by decide +kernel)] at hy{i}"]
        refs=", ".join(f"hy{i}" for i in range(len(out["sources"])))
        blocks += [f"  norm_num [sgArea,Bracket.eval,sarea] at {refs.replace(',', ' ')}",
                   f"  nlinarith only [{refs}]",""]
        return "\n".join(blocks)
    out = area["end"]
    lookup = {**initial,**{u["id"]:u for u in updates}}
    low,high = out["lower"],out["upper"]
    lidx,hidx = (len(prior)-1-prior.index(v) for v in (low,high))
    blocks += [f"  exact false_of_endpoints (index := areaIndex {bracket(out['triangle'])})",
               f"    (l := {lidx}) (u := {hidx}) (low := {rational(lookup[low]['value'])}) "
               f"(high := {rational(lookup[high]['value'])})",
               f"    {last_state} (by decide +kernel) (by decide +kernel) (by norm_num)",""]
    return "\n".join(blocks)


def render_geometric_terminal(stage, first, second, mixed, current_box):
    from port_n10_opposite_geometry import CAPS, INDEX
    terminal=stage["terminal"]
    placement=placement_type(stage,mixed)
    binders=[f"    (h{w} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(w)}))"
             for w,sg in stage["assign"].items()]
    args_sign=" ".join("h"+w for w in stage["assign"])
    parameters=[f"    (hc : Crossings V (X 0) (X 1) {first} {second})",
                f"    (hbox : {current_box}.Holds (coords a h b c e f X))",*binders]
    out=[f"theorem excluded (p : {placement} a h b c e f X)",
         *parameters[:-1],parameters[-1]+" : False := by"]
    if terminal[0]=="unsigned_box":
        return "\n".join(out+render_box_terminal(stage,stage["signs"],current_box))
    out += [f"  have hs := signs_hold p hc hbox {args_sign}"]
    if terminal[0]=="gp":
        word=terminal[1]
        a,b,c,d,e=word
        positive=get(stage["signs"],a+b+c)*get(stage["signs"],a+d+e)>0
        out += ["  let pl : Plucker := ⟨"+",".join(str(INDEX[w]) for w in word)+"⟩",
                "  have hrel := pl.relation W"]
        for term in ("first","second","third"):
            inequality=f"0 < pl.{term}.eval W" if positive else f"pl.{term}.eval W < 0"
            out += [f"  have h{term} : {inequality} := Product.read_sound (p := pl.{term})",
                    f"    (sg := {flag(positive)}) hs (by decide +kernel)"]
        out += ["  linarith only [hrel,hfirst,hsecond,hthird]",""]
    else:
        kind,word,points,value,source=terminal
        assert kind=="area_cap" and source[0] in ("box","long_6")
        if source[0]=="box":
            tri=orientation(word,stage["signs"])
            ceiling=bound_source(current_box,tri,1,value)
        else:
            tri,ceiling=CAPS["".join(sorted(word))]
        out += [f"  have hm := p.domain.triangle_checked (t := {bracket(tri)}) (sg := true)",
                f"    (ps := {lean_list(args(pt) for pt in points)}) hs (by decide +kernel)",
                f"  have hcap := {ceiling}",
                "  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,",
                "    vertices,sixConfig,nConfig,sarea] at hm hcap",
                "  nlinarith only [hm,hcap]",""]
    return "\n".join(out)


def coordinate_box(stage):
    c=stage.get("coordinate")
    return [list(pair) for pair in zip(c["low"],c["high"])] if c else None


def path_cuts(tree,node):
    from fractions import Fraction
    cuts=[]
    for i in range(1,len(node)):
        parent,branch=node[:i],node[i]
        kind,data,*_=tree[parent]
        if kind=="coordinate_split":
            assert branch in ('L','H')
            cuts.append((int(data[0]),Fraction(data[1]),branch=='L'))
    return cuts


def lean_cut(row):
    index,limit,upper=row
    return f"⟨{index},{rational(limit)},{flag(upper)}⟩"


def starting_box(tables, stage):
    from fractions import Fraction
    if stage["box"]==tables.domain["box"]:
        return None,[],[]
    node=stage['id'].rsplit('-',1)[0]
    cuts=path_cuts(tables.tree,node)
    expected=[list(map(Fraction,pair)) for pair in stage['box']]

    def fit(box):
        state=[list(map(Fraction,pair)) for pair in box]
        indices=[]
        for k,(index,limit,upper) in enumerate(cuts):
            value=min(state[index][1],limit) if upper else max(state[index][0],limit)
            if value!=state[index][int(upper)]:
                indices.append(k)
                state[index][int(upper)]=value
        return indices if state==expected else None

    source=stage["boxRef"]
    assert isinstance(source,str)
    ancestors=set()
    while source in tables.tree and source not in ancestors:
        ancestors.add(source)
        stages,lift=tables.node(source)
        assert lift is None
        for i,prior in enumerate(stages):
            box=coordinate_box(prior)
            if box is not None and (indices:=fit(box)) is not None:
                return source,stages[:i+1],indices
        source=stages[0]["boxRef"]
    if (indices:=fit(tables.domain['box'])) is not None:
        return None,[],indices
    raise ValueError(f"No checked source for the coordinate box of {stage['id']}")


def lean_stages(stages, first, second, mixed, input_namespace=None, preserve=False, lift=None):
    result=[]
    for i,stage in enumerate(stages):
        current=f"Stage{i-1}.terminalBox" if i else input_namespace
        following=stages[i+1] if i+1<len(stages) else {"terminal":None} if preserve else None
        if following is not None:
            following={**following,"terminal":None}
        result += [f"namespace Stage{i}",trace_geometry(stage,first,second,mixed,current)]
        if stage["terminal"] is None:
            result.append(render_scalar(stage,first,second,mixed,following,current,lift if following is None else None))
        else:
            assert following is None and current is not None
            result.append(render_geometric_terminal(stage,first,second,mixed,current))
        result.append(f"end Stage{i}")
    return "\n\n".join(result)+"\n\n"


def stages_wrapper(stages, first, second, mixed, source=None, preserving=False, cuts=(), indices=()):
    placement=placement_type(stages[0],mixed)
    assign=stages[0]["assign"]
    assert all(s["assign"]==assign for s in stages)
    binders=[f"    (h{w} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(w)}))" for w,sg in assign.items()]
    arguments=" ".join("h"+w for w in assign)
    build_boxes=[]
    used=set(indices)
    if source:
        name,signs,old_cuts=source
        assert signs.items() <= assign.items()
        cut_arguments=" ".join(f"hcut{cuts.index(c)}" for c in old_cuts)
        used.update(cuts.index(c) for c in old_cuts)
        build_boxes.append(f"  have hbox := {name}.bounds_hold p hc {cut_arguments} "+" ".join("h"+w for w in signs))
    elif indices:
        orbit="p.lower_in_radial_octagon p.upper_in_radial_octagon" if mixed else "(p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)"
        build_boxes.append(f"  have hbox := p.coarseBox_holds {orbit}")
    for k in indices:
        build_boxes.append(f"  have hbox := CoordinateCut.sound hbox hcut{k} (by decide +kernel)")
    for i in range(len(stages)-1):
        build_boxes.append(f"  have hbox := Stage{i}.phaseOne_box p hc{' hbox' if i or source or indices else ''} {arguments}")
    i=len(stages)-1
    goal=f"Stage{i}.terminalBox.Holds (coords a h b c e f X)" if preserving else "False"
    lemma="phaseOne_box" if preserving else "excluded"
    name="bounds_hold" if preserving else "excluded"
    cut_binders=[f"    ({'' if k in used else '_'}hcut{k} : CoordinateCut.Holds (physical a h b c e f X) {lean_cut(row)})"
                 for k,row in enumerate(cuts)]
    params=[f"    (hc : Crossings V (X 0) (X 1) {first} {second})",*cut_binders,*binders]
    return "\n".join([f"theorem {name} (p : {placement} a h b c e f X)",
                      *params[:-1],params[-1]+f" : {goal} := by",*build_boxes,
                      f"  exact Stage{i}.{lemma} p hc{' hbox' if i or source or indices else ''} {arguments}",""])


def main():
    template = """module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.@IMPORT@
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the @PAIR@ route @NODE@. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.@NAMESPACE@

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open @BASE@ (base)

"""
    from sys import argv
    for (family, domain), nodes in SCALAR_PROOFS.items():
        if len(argv) > 1 and f"{family}/{domain}" not in argv[1:]:
            continue
        mixed = family == "BIRL"
        catalogue = "MixedSigns" if mixed else "UpperSigns"
        base, _ = scalar_namespace(domain,"")
        region=domain.removeprefix(base)
        crossed = base.split("_")
        if mixed and crossed[0] not in LOWER_EDGES:
            crossed.reverse()
        first, second = (HULL.index(edge[0]) for edge in crossed)
        stem = domain.replace("_","")
        module = catalogue+"."+base.replace("_","")
        tables = Tables(ROOT/"n10/hand"/f"N6_{family}_TABLES"/domain)
        rendered_bounds={}
        def configure(header):
            if region:
                module="Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion"
                return header.replace("\n/-!",f"public import {module}\n\n/-!",1)
            return header
        def seal(stages, namespace, file, preserving=False,lift=None):
            if region:
                for s in stages:
                    s["region"]=region
            stage=stages[0]
            source,history,indices=starting_box(tables,stage)
            cuts=path_cuts(tables.tree,stage['id'].rsplit('-',1)[0])
            source_module=None
            if source:
                key=(source,len(history))
                source_name=rendered_bounds.get(key)
                if source_name is None:
                    source_name="Bounds"+source.capitalize()
                    if source_name in rendered_bounds.values():
                        source_name+=f"Phase{len(history)}"
                parent_file=stem+source_name
                parent_ns=catalogue+"."+base+"."+source_name
                if key not in rendered_bounds:
                    seal(history,parent_ns,parent_file,preserving=True)
                    rendered_bounds[key]=source_name
                source_module=(source_name,history[0]["assign"],path_cuts(tables.tree,source))
            header = configure(template.replace("@NODE@",file.removeprefix(stem)).replace("@NAMESPACE@",namespace)
                      .replace("@BASE@",catalogue+"."+base).replace("@IMPORT@",module)
                      .replace("@PAIR@","/".join(crossed)))
            if source:
                new_import=f"public import Heilbronn.Ten.SixBoundary.OppositeCaps.{catalogue}.{parent_file}\n"
                header=header.replace("\n/-!",new_import+"\n/-!",1)
            if not source and not preserving and len(stages)==1 and not cuts:
                code=header+trace_geometry(stage,first,second,mixed)+"\n\n"+render_scalar(
                    stage,first,second,mixed,lift=lift)
            else:
                starting=f"{source_name}.Stage{len(history)-1}.terminalBox" if source else None
                if indices:
                    initial=lean_list(f"({rational(lo)},{rational(hi)})" for lo,hi in stage['box'])
                    header+=f"def splitBox : Box := {initial}\n\n"
                    starting="splitBox"
                code=header+lean_stages(stages,first,second,mixed,starting,preserving,lift)
                code+=stages_wrapper(stages,first,second,mixed,source_module,preserving,cuts,indices)
            write(TARGET/catalogue/(file+".lean"),
                  code+"\nend Heilbronn.Ten.SixBoundary.OppositeCaps."+namespace+"\n")
        for node in nodes:
            stages,lift = tables.node(node)
            if region:
                for s in stages:
                    s["region"]=region
            stage = stages[0]
            next_stage = stages[1] if len(stages)>1 else None
            _, leaf = scalar_namespace(domain,node)
            ns = catalogue+"."+base+"."+leaf
            if lift or path_cuts(tables.tree,node) or stage["box"]!=tables.domain["box"] or (any(s["terminal"] is not None for s in stages) and
                    not (len(stages)==2 and next_stage["terminal"] and next_stage["terminal"][0]=="unsigned_box")):
                seal(stages,ns,stem+node.capitalize(),lift=lift)
                continue
            header = configure(template.replace("@NODE@",node).replace("@NAMESPACE@",ns)
                      .replace("@BASE@",catalogue+"."+base).replace("@IMPORT@",module)
                      .replace("@PAIR@","/".join(crossed)))
            if next_stage is None or next_stage["terminal"] is not None:
                assert len(stages)<=2
                code=header+trace_geometry(stage,first,second,mixed)+"\n\n"+render_scalar(
                    stage,first,second,mixed,next_stage)
            else:
                assert all(s["assign"]==stage["assign"] and s["terminal"] is None for s in stages)
                code=header
                for i,s in enumerate(stages):
                    bound=f"Stage{i-1}.terminalBox" if i else None
                    follow=stages[i+1] if i+1<len(stages) else None
                    code += f"namespace Stage{i}\n\n"+trace_geometry(s,first,second,mixed,bound)+"\n\n"
                    code += render_scalar(s,first,second,mixed,follow,bound)+f"\nend Stage{i}\n\n"
                binders=[f"    (h{w} : OrientHolds {flag(sg>0)} (Bracket.eval W {bracket(w)}))"
                         for w,sg in stage["assign"].items()]
                arguments=" ".join("h"+w for w in stage["assign"])
                placement=placement_type(stage,mixed)
                build_boxes=[f"  have hbox := Stage{i}.phaseOne_box p hc{' hbox' if i else ''} {arguments}"
                             for i in range(len(stages)-1)]
                code += "\n".join([f"theorem excluded (p : {placement} a h b c e f X)",
                    f"    (hc : Crossings V (X 0) (X 1) {first} {second})",
                    *binders[:-1],binders[-1]+" : False := by",
                    *build_boxes, f"  exact Stage{len(stages)-1}.excluded p hc hbox {arguments}",""])
            write(TARGET/catalogue/(stem+node.capitalize()+".lean"),
                  code+"\nend Heilbronn.Ten.SixBoundary.OppositeCaps."+ns+"\n")


if __name__ == "__main__":
    main()
