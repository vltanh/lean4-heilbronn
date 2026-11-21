#!/usr/bin/env python3
"""Translate weighted opposite-cap terminals to the common polynomial checker."""

from fractions import Fraction
from math import lcm

from audit_c1_iirtt_lifted import Lift, area
from n6_side_sources import SideSources
from audit_n6_birl import BIRLSources
from port_n10_irrt_tables import lean_list, polynomial
from port_n10_two_lower_side import bracket, flag, get, rational


def weight_terms(stage, lift, mixed):
    region=stage.get('region')
    model=Lift(stage,lambda s: BIRLSources(region,s) if region else SideSources(s,lower=mixed))
    sums=[]

    def end(name, upper, normalized=False):
        if name.startswith('v'):
            return ('endpoint',int(name[1:]),upper,normalized)
        return ('factor',('hi_' if upper else 'lo_')+name)

    if lift['mode']=='unit_cube':
        assert lift['roll']==0
        for weight,(kind,*entry) in lift['weights']:
            if kind=='cube':
                indices,sides=entry
                factors=[end(f'v{i}',s,True) for i,s in zip(indices,sides)]
            else:
                factors=[('factor',kind)]
                if entry:
                    i,side=entry
                    factors.append(end(f'v{i}',side,True))
            sums.append((weight,factors))
    else:
        assert lift['mode'] in (1,2) and lift['roll'] in (0,1,2)
        for weight,desc in lift['weights']:
            _,equality=model.factor(desc,lift['mode'],lift['roll'])
            if equality:
                continue
            kind,*entry=desc
            if kind=='rectangle':
                x,y,corner=entry
                factors=[end(x,corner in (1,3)),end(y,corner in (1,2))]
            elif kind in ('physical_bound','physical_endpoint'):
                factors=[('factor',entry[0])]
                if kind=='physical_endpoint':
                    factors.append(end(f'v{entry[1]}',entry[2]=='hi'))
            elif kind=='contact':
                high,low=entry[0].split('_ge_')
                factors=[('factor','order_'+high+low)]
            elif kind=='pentagon_strength':
                side,index=entry
                key={'capped_x':'pent_hiX','capped_y':'pent_hiY'}[side]
                factors=[('factor',f'{key}_{index}')]
            else:
                assert kind=='relation'
                i,=entry
                tag=stage['area']['relations'][i]['rel'][0]
                assert tag in ('quad','linear','support'),tag
                factors=[('factor',f'{tag}_{i}')]
            assert weight>0
            sums.append((weight,factors))
        for name,coef in lift['residual'].items():
            coefficient=Fraction(coef)
            parts=name.split('*')
            for first in parts.copy():
                if first.startswith('v'):
                    continue
                parts.remove(first)
                if coefficient:
                    upper=coefficient>0
                    sums.append((abs(coefficient),[end(first,upper),*(('nonneg',p) for p in parts)]))
                    coefficient *= model.source.bounds[first][upper]
    return model.source,sums


def weighted_factors(stage,source,sums,base_factors):
    """Return the physical atoms and their geometric proofs, with shared scalar sources."""
    rows={}
    definitions=[]
    proofs=[]
    n=len(base_factors)
    denominator=lcm(*(Fraction(weight).denominator for weight,_ in sums))

    def atom(key):
        if key[0]=='factor':
            return base_factors[key[1]]
        if key in rows:
            return rows[key]
        i=n+len(rows)
        rows[key]=i
        if key[0]=='endpoint':
            _,axis,upper,normalized=key
            lo,hi=source.box[axis]
            limit=hi if upper else lo
            side='upper' if upper else 'lower'
            sign=-1 if upper else 1
            scale=1/(hi-lo) if normalized else 1
            formula={(axis,):scale*sign,():-scale*sign*limit}
            start=[f"  · have hbnd := (hbox {axis}).{2 if upper else 1}",
                   f"    have h' : {'coords a h b c e f X '+str(axis)+' ≤ '+rational(limit) if upper else rational(limit)+' ≤ coords a h b c e f X '+str(axis)} := by",
                   f"      norm_num [Box.{side},@CURRENT_BOX@] at hbnd", "      exact hbnd"]
            finish="norm_num [coords,physical] at h'\n    linarith only [h']"
        else:
            assert key[0]=='nonneg'
            name=key[1]
            if name.startswith('v'):
                axis=int(name[1:]); lo=source.box[axis][0]
                formula={(axis,):1}
                start=[f"  · have hbnd := (hbox {axis}).1",
                       f"    norm_num [Box.lower,@CURRENT_BOX@,coords,physical] at hbnd"]
                finish="linarith only [hbnd]"
            else:
                sg=flag(get(stage['signs'],name)>0)
                formula=area(stage,name)
                start=[f"  · have hbnd := (p.domain.area_vars (areaIndex {bracket(name)})).1",
                       f"    rw [← signed_areaVars_index {bracket(name)} {sg} hs (by decide) (by decide +kernel)] at hbnd",
                       "    norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hbnd"]
                finish="nlinarith only [hbnd]"
        definitions.append(f"def factor{i} : Polynomial := {polynomial(formula)}")
        proofs.extend([*start,f"    unfold factor{i}","    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]",
                       f"    {finish}"])
        return i

    terms=[f"({int(weight*denominator)},{lean_list(map(str,(atom(t) for t in terms)))})" for weight,terms in sums]
    return definitions,proofs,terms,n+len(rows)
