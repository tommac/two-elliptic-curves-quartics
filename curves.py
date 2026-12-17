"""Exact construction over Q. Run without arguments for the arithmetic replay."""
import sys
from fractions import Fraction as F
from itertools import combinations, product

def check(condition, message):
    if not condition:
        raise ArithmeticError(message)

def disc(c):
    _, a,b,d = c
    return a*a*b*b - 4*b**3 - 4*a**3*d - 27*d*d + 18*a*b*d

def curves(a,b,c,d):
    """Return two monic cubics in descending order for x^4+a*x^3+b*x^2+c*x+d."""
    a,b,c,d = map(F,(a,b,c,d))
    h = -a/4
    p = b + 3*a*h + 6*h**2
    q = c + 2*b*h + 3*a*h**2 + 4*h**3
    r = d + c*h + b*h**2 + a*h**3 + h**4
    t,s,n = -2*p, p*p-4*r, q*q
    if disc((1,-t,s,-n)) == 0:
        raise ValueError("The quartic must be separable.")
    if not n:
        # Replace the one zero resolvent root by a rational square.
        z = next(z for z in (1,4,9) if z*z-t*z+s)
        t,s,n = t+z, s+t*z, s*z
    first = (1,-t,s,-n)
    second = (1,-2*s,s*s+t*n,-n*(s*t-n))
    check(disc(first)*disc(second) != 0, "singular curve")
    return first,second

def multiply(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            out[i+j] += x*y
    return tuple(out)

def from_roots(roots):
    out=(1,)
    for x in roots:
        out=multiply(out,(1,-x))
    return out

def evaluate(f,x):
    y=0
    for a in f:
        y=y*x+a
    return y

def divides(f,g,p):
    rem=list(f)
    for i in range(len(f)-len(g)+1):
        a=rem[i]
        for j,c in enumerate(g):
            rem[i+j]=(rem[i+j]-a*c)%p
    return not any(rem)

def mat(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return tuple(x%2 for x in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))

def replay():
    test=(1,0,-539,1925,-616)
    for p in (7,11):
        check(all(a%p==0 for a in test[1:]) and test[-1]%(p*p)!=0,'Eisenstein')
    check([x for x in range(3) if evaluate(test,x)%3==0]==[1], 'linear factor')
    check((4-2*539+1925)%3!=0,'simple root')
    check(all((a-b)%25==0 for a,b in zip(test,(1,0,-14,0,9))),'local model')
    check(2 not in {x*x%5 for x in range(5)} and pow(2,2,5)==4,'unit classes')
    print('Quartic example verified at 3, 5, 7 and 11.')
    display(curves(*test[1:]))
    check(curves(0,0,-1,-1)==((1,0,4,-1),(1,-8,16,1)),'small example')
    count=zeros=0
    for roots in combinations(range(-8,9),4):
        f=from_roots(roots)
        first,second=curves(*f[1:])
        mean=F(sum(roots),4)
        z=[(roots[0]+y-2*mean)**2 for y in roots[1:]]
        if 0 in z:
            zeros+=1
            z[z.index(0)]=next(x for x in (1,4,9) if x not in z)
        w=[x*(sum(z)-x) for x in z]
        check(first==from_roots(z) and second==from_roots(w),'coefficient formulas')
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
            check((w[i]-w[j])*(w[i]-w[k])==
                  z[j]*z[k]*(z[i]-z[j])*(z[i]-z[k]),'half displacement ratio')
        count+=1
    print(f'{count} split quartics checked, including {zeros} with a zero pair sum.')
    mats=list(product(range(2),repeat=4))
    group=[g for g in mats if (g[0]*g[3]-g[1]*g[2])%2]
    orbit={mat(mat(g,(0,1,0,0)),(g[3],g[1],g[2],g[0])) for g in group}
    span={(0,0,0,0)}
    for y in orbit:
        span |= {tuple(a^b for a,b in zip(x,y)) for x in span}
    check(len(group)==6 and len(orbit)==3 and span=={x for x in mats if x[0]==x[3]},'trace-zero span')
    print('All six change-of-basis matrices checked. The orbit spans the eight trace-zero matrices.')
    q=(1,0,0,0,-1,-1)
    check(not any(divides(q,(1,)+g,3) for d in (1,2)
                  for g in product(range(3),repeat=d)), 'quintic modulo 3')
    check(tuple(a%2 for a in multiply((1,1,1),(1,1,0,1)))==tuple(a%2 for a in q),'quintic modulo 2')
    check(5**5-4**4==19*151==2869,'quintic discriminant')
    print('Quintic factors and discriminant arithmetic checked.')

def display(pair):
    for i,cubic in enumerate(pair,1):
        print(f'E{i}  y^2 = x^3 + ({cubic[1]}) x^2 + ({cubic[2]}) x + ({cubic[3]})')

if __name__=='__main__':
    if len(sys.argv)==1:
        replay()
    elif len(sys.argv)==5:
        display(curves(*sys.argv[1:]))
    else:
        sys.exit('Usage: python3 curves.py [a b c d] for x^4+a*x^3+b*x^2+c*x+d')
