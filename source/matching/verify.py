"""Rational interval bounds for the support constant of collinear tensors.

Run with Python 3 and assertions enabled. Decimal operations only propose a grid.
All bounds are checked with integer endpoints rounded outwards.
"""
from fractions import Fraction
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

D = 10**28


class Interval:
    """Endpoints are integers in units of 1/D."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert type(lo) is int and type(hi) is int and lo <= hi
        self.lo = lo
        self.hi = hi

    def __repr__(self):
        def exact(x):
            y = abs(x)
            return ("-" if x < 0 else "") + str(y//D) + "." + str(y % D).zfill(28)
        return "[" + exact(self.lo) + ", " + exact(self.hi) + "]"

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = Q(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-Q(other))

    def __rsub__(self, other):
        return Q(other)+(-self)

    def __mul__(self, other):
        if type(other) is int and other >= 0:
            return Interval(other*self.lo, other*self.hi)
        other = Q(other)
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        xs = (a*c,a*d,b*c,b*d)
        return Interval(min(xs)//D, -(-max(xs)//D))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int and other > 0:
            return Interval(self.lo//other, -(-self.hi//other))
        other = Q(other)
        assert other.lo > 0
        return self * Interval(D**2//other.hi, -(-D**2//other.lo))

    def __rtruediv__(self, other):
        return Q(other).__truediv__(self)

    def __lt__(self, other):
        return self.hi < Q(other).lo

    def __gt__(self, other):
        return self.lo > Q(other).hi


def Q(x):
    if isinstance(x,Interval):
        return x
    assert type(x) in (int, str, Fraction)
    if type(x) is int:
        return Interval(x*D,x*D)
    y=Fraction(x)*D
    return Interval(y.numerator//y.denominator,-((-y.numerator)//y.denominator))


def sqrt(x):
    x=Q(x)
    assert x.lo>=0
    return Interval(isqrt(x.lo*D),isqrt(x.hi*D)+1)


def exp(x):
    x=Q(x)/8
    assert max(x.hi,-x.lo)<=D//2
    v=Q(1)
    s=Q(1)
    for k in range(1,31):
        v=v*x/k
        s=s+v
    assert 2*D < factorial(31)
    s=s+Interval(-1,1)
    for _ in range(3):
        s=s*s
    return s


def log(x):
    x=Q(x)
    u=(x-1)/(x+1)
    assert 10*max(u.hi,-u.lo)<=7*D
    n=104
    assert 2*Fraction(7,10)**(2*n+1)/((2*n+1)*(1-Fraction(49,100)))<Fraction(1,D)
    u2=u*u
    term=u
    s=Q(0)
    for j in range(n):
        s=s+term/(2*j+1)
        term=term*u2
    return 2*s+Interval(-1,1)


e=exp(1)
beta=log(e+sqrt(e*e-1))
L=2*beta
q=exp(-L)
A=beta*(1-q)
K0=1-q-q*L
assert L>"3.3149" and L<"3.3150"
assert q>"0.03633" and q<"0.03634"
assert K0>"0.84" and A>"1.597" and A<"1.598"
assert q*exp(".91")<".091"
print("L",L,"q",q,"A",A,"K",K0)


def weak(t):
    z=(t+q*L)/(1-q)
    return z-1-log(z)


def upper(k,n=1024):
    step=(k-K0)/n
    s=Q(0)
    for j in range(1,n+1):
        x=K0+j*step
        s=s+weak(x)/x
    upper_sum=A*(1+log(k/A))-k+step*s
    derivative=A-k+weak(k)
    print("k",k,"upper sum",upper_sum,"derivative",derivative)
    return upper_sum,derivative


left,dl=upper(Q("1.8"))
right,dr=upper(Q("2.25"))
assert left<".059041" and right<".059948" and dl>".100" and dr<"-.093"


def div(r):
    return -q*r*L+(1-q*r)*log((1-q*r)/(1-r))


X=Q(1)
cost=Q(0)
t=Q(0)
for r,duration in [(".5",".3"),(".3",".3"),(".15",".2")]:
    r=Q(r)
    duration=Q(duration)
    X=X-(exp(-t)-exp(-t-duration))*r
    cost=cost+duration*div(r)
    t=t+duration
trial=-A*log(X)-cost
assert trial>".060574"
print("Feasible three-step value",trial)

# In the example M_11 = 23 * 89, R = log(89) / log(23).
log23=log(Q(23)/16)+4*log(2)
log89=log(Q(89)/64)+6*log(2)
power=exp(L*log89/(2*log23))
assert power*power>115 and power*power<116


top=Q("2.25")
z0=(top+q*L)/(1-q)
assert z0<"2.461" and q*z0<".09" and log(z0)<".91"
assert log(top/K0)<".983"
assert log(z0)*log(top/K0)/2<".45"
assert exp("-2.4")>".09" and 1-Q("3.4")*exp("-2.4")>".69"
d=Q("1.78")
assert exp(d)<1+d+d*d and d/(1+d+d*d)<".30"
print("Endpoint, path and contraction inequalities certified.")



def proposed_grid(n, k, b):
    """Return exact decimal knots for independent interval verification."""
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 34
        e = Decimal(1).exp()
        L = 2 * (e + (e*e - 1).sqrt()).ln()
        q = (-L).exp()
        k = Decimal(k)
        step = Decimal(b) / n
        current = ((k + q*L) / (1 - q)).ln()
        values = [current]
        previous = current / 2
        for j in range(1, n):
            current = max(Decimal(0), current - step)
            target = k * (-step*j).exp()
            for _ in range(4):
                m = (previous + current/2) / j
                z = current.exp()
                r = q * m.exp()
                residual = z - r - q*L + r*(m-current) - target
                current -= residual / (z-r+r*(m-current)/(2*j))
            values.append(current)
            previous += current
        values.append(Decimal(0))
        return [Q(f"{v:.22f}") for v in values]


def optimal_value_certificate(n=8192):
    """All quantities after proposed_grid use outward integer intervals."""
    ks="2.01801073105"
    bs=".868287227105"
    ls=proposed_grid(n,ks,bs)
    k,b=Q(ks),Q(bs)
    step=b/n
    assert b>".86" and b<".87" and k>"1.8" and k<"2.25"
    assert ls[-1].lo==ls[-1].hi==0
    assert ls[0]<".91"
    # Certify all knots and collect integrand values and likelihood factors.
    err=0
    previous=Q(0)
    ys=[]
    weights=[]
    for j,l in enumerate(ls):
        if j:
            assert l<ls[j-1] and ls[j-1]-l<step
            m=(previous+l/2)/j
        else:
            m=l
        previous+=l if j else l/2
        r=q*exp(m)
        z=exp(l)
        assert r<".090" and z<"2.461"
        residue=z-r-q*L+r*(m-l)-k*exp(-step*j)
        err=max(err,residue.hi,-residue.lo)
        ys.append(z-1-l)
        weights.append(1/(1-r/z))
    knot_error=Interval(0,err)
    assert knot_error<"0.00000000000227"
    # The residual has second derivative at most 5 on each open mesh cell.
    # Divide by .909*(1-.1) to bound distance from the exact fixed point.
    lerr=(knot_error+5*step*step/8)/(Q(".909")*Q(".9"))
    assert lerr<".00000000859"
    # For u>b, l=0. Until 1 the residual at that value increases.
    assert Q("1.8")/e > Q(".091")*Q(".91")*Q(".91")/b
    # Trapezoid integration for z-1-log z.
    dual_grid=step*(sum(ys)-(ys[0]+ys[-1])/2)
    dual_error=Q("1.5")*lerr+Q(".21")*step*step
    dual=dual_grid+Interval(-dual_error.hi,dual_error.hi)
    objective=A*(1+log(k/A))-k+dual
    # Cumulative log CDF using A(u)=1/(1-q exp(m-l)).
    bsum=Q(0)
    cdfs=[exp(-b)]
    for j in reversed(range(n)):
        bsum+=(ls[j+1]-ls[j])*(weights[j+1]+weights[j])/2
        cdfs.append(exp(bsum-step*j))
    grid_X=step*(sum(cdfs)-(cdfs[0]+cdfs[-1])/2)+exp(-b)
    xerr=Q("1.5")*lerr+Q(".59")*step
    Xtrue=grid_X+Interval(-xerr.hi,xerr.hi)
    gradient=A-k*Xtrue
    maxgrad=Interval(0,max(-gradient.lo,gradient.hi))
    # The logarithmic derivative has secant slopes at most -.4.
    assert Q("1.8")*(1/e-Q(".21")*(1-1/e))>".4"
    best=objective+maxgrad*maxgrad/Q(".8")
    assert objective>".0645366121104" and objective<".0645366425851"
    assert gradient>"-.000126223" and gradient<".000126224"
    assert best>".0645366121104" and best<".0645366625004"
    coefficient=2*exp(-best/A)
    assert coefficient>"1.92079994" and coefficient<"1.92080001"
    print("Largest absolute knot residual upper bound",knot_error)
    print("Uniform bound on error of log z",lerr)
    print("Value at the trial k",objective)
    print("Logarithmic derivative at the trial k",gradient)
    print("Global variational optimum",best)
    print("Certified coefficient of exp(L R)",coefficient)


optimal_value_certificate()
