"""Generate rational witnesses for Figure 2, Appendix B.5.

The solver proposes the witnesses. Only the generated Lean proofs are trusted.
Run with uv run --with cvxpy --with clarabel verification/Figure.py.
"""
import csv
from fractions import Fraction as F
from math import isqrt, sqrt
from pathlib import Path

import cvxpy as cp

ROOT = Path(__file__).resolve().parents[1]
SCALE = 10**16


def gm(x, y):
    return cp.geo_mean(cp.hstack([x, y]))


def floor_gain(x, y):
    return F(isqrt(int(4*x*y*SCALE**2)), SCALE)


def witness(d, e, next_d, next_e):
    x = cp.Variable(3, nonneg=True)
    y = cp.Variable(3, nonneg=True)
    z = 2*cp.sum(y)
    score = z/(2*sqrt(2)) + 2*gm(x[0]/2+x[2], y[0]/2+y[2]) + 2*gm(x[1]+y[0]/2, y[1]+x[0]/2)
    early = 2*sum(gm(x[i], y[i]) for i in range(3))
    opts = dict(solver='CLARABEL', tol_gap_abs=2e-10, tol_gap_rel=2e-10,
                tol_feas=2e-10, max_iter=400)
    cp.Problem(cp.Maximize(score), [cp.sum(x)+z == 1, early >= float(d)]).solve(**opts)
    X, Y = [[F(round(float(t)*SCALE), SCALE) for t in w.value] for w in (x, y)]
    X[0] += 1-sum(X)-2*sum(Y)
    # Mix very slightly toward the endpoint if rounding missed the constraint.
    for k in [0]+[10**j for j in range(11)]:
        t = F(k,10**13)
        c,b,a = [(1-t)*s+t*h for s,h in zip(X, [F(7,24),F(5,24),0])]
        r,s,w = [(1-t)*v+t*h for v,h in zip(Y, [F(7,48),F(5,48),0])]
        i,j,l = floor_gain(c,r),floor_gain(b,s),floor_gain(a,w)
        if i+j+l >= d:
            break
    assert i+j+l >= d and min(c,b,a,r,s,w) >= 0
    z = 2*(r+s+w)
    h,k,q = floor_gain(z/4,z/8),floor_gain(c/2+a,r/2+w),floor_gain(b+r/2,s+c/2)
    upper = (1-h-k-q)/2
    u,v,iu,iv,mu,m = [cp.Variable(nonneg=True) for _ in range(6)]
    cons = [cp.inv_pos(u) <= iu, cp.inv_pos(v) <= iv]
    for left,right in zip(((u+iv)/2,v,u), ((iu+v)/2,iv,iu)):
        A,B = m-left, 2*m-1/sqrt(2)-right
        cons.append(cp.SOC(A+B,cp.hstack([A-B,2*mu])))
    cp.Problem(cp.Minimize(m-mu*float(d)),cons).solve(**opts)
    u,v,mu,m = [F(round(float(t.value)*SCALE), SCALE) for t in (u,v,mu,m)]
    f = F(353553390593273763,10**18)
    for j0 in range(14):
        M = m + F(10**j0, SCALE)
        blocks = [(M-(u+1/v)/2,2*(M-f)-(1/u+v)/2), (M-v,2*(M-f)-1/v),(M-u,2*(M-f)-1/u)]
        if all(A>=0 and B>=0 and A*B>=mu**2 for A,B in blocks):
            break
    else:
        raise ArithmeticError(d)
    lower = (1-M+mu*d)/2
    delta = max(upper-e,e-lower)
    gap = next_e-(1-M+mu*next_d)/2
    return [d,e,next_d,next_e,c,b,a,r,s,w,i,j,l,h,k,q,u,v,mu,M],delta,gap


def literal(q):
    return f'({q.numerator}/{q.denominator})' if q.denominator != 1 else str(q.numerator)


def main():
    with (ROOT / 'paper/frontier.csv').open() as stream:
        rows = [(F(r['backup'])/50-1,F(r['error'])/100) for r in csv.DictReader(stream)]
    assert len(rows) == 80
    ws = [witness(*a,*b) for a,b in zip(rows, rows[1:])]
    print('Max vertex error',max(float(w[1]) for w in ws))
    print('Max left supporting line gap',max(float(w[2]) for w in ws))
    lines = ['import Quantum.Spin.Figure.Certificates', '', 'noncomputable section',
             'namespace Quantum.Spin.Plot',
             '-- Each interval has its own kernel proof. Check them serially on small machines.',
             'set_option Elab.async false', 'set_option maxHeartbeats 4000000',
             'set_option maxRecDepth 8000', '']
    for idx,(w,_,_) in enumerate(ws):
        label = f'w{idx:02d}'
        lines += [f'def {label} : Witness := ⟨'+', '.join(map(literal,w))+'⟩',
                  f'theorem {label}_ok : Valid {label} := by decide +kernel', '']
    lines.append('end Quantum.Spin.Plot')
    (ROOT / 'Quantum/Spin/Figure/PlotData.lean').write_text('\n'.join(lines)+'\n')


if __name__ == '__main__':
    main()
