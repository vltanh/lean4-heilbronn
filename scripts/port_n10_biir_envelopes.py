#!/usr/bin/env python3
"""Prove the affine upper envelopes of BIIR area relations."""

from fractions import Fraction

from port_n10_biir_areas import support_relation
from audit_c1_iirtt_lifted import add, area, mul, scale
from c1_box_product_sum import terms_of_relation


def envelope(name, stage, source, area_bound, physical_poly):
    _,index,direction,bits = name.split('_')
    direction = int(direction)
    item = stage['area']['relations'][int(index)]
    rows = terms_of_relation(item['rel'])
    assert len(rows) == len(bits)
    raw,products,body = [],[],[]
    for i,((factor,x,y),bit) in enumerate(zip(rows,bits)):
        coefficient = Fraction(factor)*direction
        px = area(stage,x)
        raw.append(scale(mul(px,area(stage,y)) if y else px,coefficient))
        if not y:
            continue
        xhi = bit == '1'
        yhi = not xhi if coefficient > 0 else xhi
        left,right = f"hl{i}",f"hr{i}"
        body += [area_bound(word,'hi' if hi else 'lo',stage,source,hyp)
                 for word,hi,hyp in [(x,xhi,left),(y,yhi,right)]]
        product = f"hp{i}"
        body.append(f"  have {product} := mul_nonneg (sub_nonneg.mpr {left}) (sub_nonneg.mpr {right})")
        products.append(product)
    actual = physical_poly(add(*raw))
    if item['rel'][0] == 'support':
        assert direction == 1
        _,support = support_relation(item,stage['signs'])
        relation = f"""    have hs' := {support}
    norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
      OneCorner.LowerCentralSidePair.supportRate] at hs' ⊢
    nlinarith only [hs']"""
    else:
        relation = "    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl"
    body.append(f"""  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval {actual} phys := by
{relation}
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,{','.join(products)}]""")
    return '\n'.join(body)
