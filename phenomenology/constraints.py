"""Conditional EFT checks for arXiv:1012.4574. Use Python 3.10+ and NumPy.
Read README.md before interpreting any number. No fitting or external access.
"""
from pathlib import Path
from math import sqrt, pi
from itertools import product
import numpy as np
import csv, json

HERE = Path(__file__).resolve().parent
data = json.loads((HERE/'inputs.json').read_text())
c = data['constants']
fit = data['global_fit_Dec_2026_Table_I']
demo = data['illustrations_only']
v2 = 1/(2*sqrt(2)*c['GF_GeV_minus2'])  # (v_EW / sqrt(2))**2, GeV^2
q = np.array([row[1]%4 for row in data['Table_E2'].values()])
dirac_mask = (1 + 0 + q)%4 == 2
majorana_mask = np.add.outer(q,q)%4 == 2

def check(condition, label):
    if not condition:
        raise ValueError(label)

def csvfile(name, header, rows):
    # Take a reference snapshot if asked, otherwise compare without writing.
    from io import StringIO
    import sys
    out = StringIO()
    writer = csv.writer(out,lineterminator='\n')
    writer.writerow(header.split())
    for row in rows:
        writer.writerow([x if isinstance(x,str) else format(x,'.11g') for x in row])
    dest = HERE/name
    if sys.argv[1:]==['--write']:
        dest.write_text(out.getvalue())
    else:
        check(out.getvalue()==dest.read_text(), 'Stored result differs in '+name)

def masses(order, x, solar, atm):
    if order=='NO': return np.sqrt([x*x,x*x+solar,x*x+atm])
    return np.sqrt([x*x+atm,x*x+atm+solar,x*x])

def pmns(order):
    p=fit[order]
    s12,s13,s23 = (sqrt(x) for x in (fit['sin2_12'],p['sin2_13'],p['sin2_23']))
    c12,c13,c23 = (sqrt(1-x*x) for x in (s12,s13,s23))
    d = np.exp(1j*pi*p['delta_over_pi'])
    U = np.array([[c12*c13,s12*c13,s13/d],
                  [-s12*c23-c12*s23*s13*d,c12*c23-s12*s23*s13*d,s23*c13],
                  [s12*s23-c12*c23*s13*d,-c12*s23-s12*c23*s13*d,c23*c13]])
    check(np.max(abs(U.conj().T@U-np.eye(3))) < 1e-13, 'unitarity')
    return U

def witness(U,m_eV):
    # Arbitrary illustrative heavy scale cancels from the output m_nu.
    # Orthogonal-column cancellation uses transpose, not Hermitian conjugation.
    M = demo['singlet_mass_GeV']
    m = m_eV * 1e-9  # GeV
    B = sqrt(max(m)) * np.eye(3)
    X = np.column_stack([np.diag(np.sqrt(m)),B,1j*B,np.zeros((3,2))])
    D = 1j*sqrt(M)*U.conj()@X
    MR = M*np.eye(11)
    check(np.all(D[:,~dirac_mask]==0) and np.all(MR[~majorana_mask]==0),'selection')
    check(np.linalg.matrix_rank(D)==3 and np.linalg.matrix_rank(MR)==11,'ranks')
    observed = -D @ np.linalg.solve(MR,D.T) * 1e9
    check(np.max(abs(U.T@observed@U - np.diag(m_eV)))<1e-14,'Majorana mass')
    check(np.linalg.matrix_rank(observed,tol=1e-13)==np.count_nonzero(m_eV),'light rank')
    return np.linalg.norm(D,ord=2)

def io_floor(d,s,x,y):
    # d=abs(Delta m31^2), s=Delta m21^2, x=sin^2(theta12), y=sin^2(theta13)
    a=(1-y)*(1-x-x*sqrt(1+s/d))
    check(a>y>=0,'triangle floor domain')
    return sqrt(d*(a*a-y*y))

def main():
    check(tuple(q)==(1,)*9+(3,)*2,'charge transcription')
    check(np.sum(dirac_mask)*3==27 and np.sum(majorana_mask)==85,'masks')
    print('27 possible Dirac entries, 85 ordered Majorana entries, 48 symmetric entries.')
    vals=[]
    for order,light in product(('NO','IO'),demo['lightest_eV']):
        p=fit[order]
        U=pmns(order)
        m=masses(order,light,fit['solar_eV2'],p['abs_31_eV2'])
        lengths=abs(U[0])**2 * m
        low=max(0,2*max(lengths)-sum(lengths))
        high=sum(lengths)
        beta=sqrt(np.dot(m,lengths))
        dnorm=witness(U,m)
        floor=io_floor(p['abs_31_eV2'],fit['solar_eV2'],fit['sin2_12'],p['sin2_13']) if order=='IO' else 0.
        check(low>=floor-1e-14,'phase bound')
        vals.append([order,light,*m,sum(m),beta,low,high,floor,dnorm])
    csvfile('examples.csv','ordering lightest_eV m1_eV m2_eV m3_eV sum_eV beta_eV bbmin_eV bbmax_eV all_lightest_bb_floor_eV witness_Dnorm_GeV',vals)
    print('Four full-rank heavy and Dirac examples pass. Both orderings at rank two and three.')
    b=fit['IO_3sigma_box']
    boxfloor=io_floor(b['min_abs_31_eV2'],b['max_solar_eV2'],b['max_sin2_12'],b['max_sin2_13'])
    print(f'Inverted rectangular envelope lower floor {1000*boxfloor:.5f} meV')
    results=[]
    for label,source in [('Dec_fit',fit),('JUNO',data['JUNO_207day'])]:
        for o in ('NO','IO'):
            d=source[o]['abs_31_eV2'] if o in source else source[o+'_abs_31_eV2']
            m=masses(o,0,source['solar_eV2'],d)
            cap=v2/(max(m)*1e-9)
            results.append([label,o,max(m),sum(m),cap,1/cap])
    csvfile('constraints.csv','input ordering min_heaviest_eV min_sum_eV Mmin_over_Ynorm2_sinbeta2_max_GeV KappaNorm_times_sinbeta2_min_per_GeV',results)
    width=c['hbar_GeV_s']/(data['SK_p_Knu_90pct_years']*c['julian_year_seconds'])
    m=c['mp_GeV']
    kin=m/(32*pi)*(1-(c['mKplus_GeV']/m)**2)**2
    amp=sqrt(width/kin)
    csvfile('limits.csv','Knu_Gamma_ceiling_GeV Knu_factor_GeV Knu_Anorm_ceiling IO_bb_rectangular_floor_eV',[[width,kin,amp,boxfloor]])
    print(f'K+ invisible partial width < {width:.6g} GeV and amplitude norm < {amp:.6g}.')
    csvfile('singlets.csv','epsilon Eq3_8_contraction_bound',[[e,32*e**13] for e in demo['vev_ratio']])
if __name__=='__main__':
    main()
