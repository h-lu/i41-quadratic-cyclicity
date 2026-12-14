"""Exact auxiliary calculations for Appendix C.

No integration of a sample orbit. The symbolic checks start with the affine
field. Bounds use e <= 1/4096 and rho=e**32 after the indicated powers of
e have been removed. The geometric arguments are in Appendix C.

At fixed n we omit n subscripts on the scale and coefficients. In
pullback_and_charts, B first denotes the coordinates of O_- after pullback
and then the factor Z_sigma in the signed chart. The sign table uses D for
Delta_n, distinct from the velocity D in the symbolic calculations.
"""
from argparse import ArgumentParser
from fractions import Fraction as F

from sympy import Matrix, Poly, Rational, atan, cancel, diff, log, sqrt, symbols


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def same(left, right, label):
    residual = cancel(left - right)
    check(residual == 0, f"{label} residual {residual}")


X, Y, x, y = symbols("X Y x y")
A, c, b, a, k, rho = symbols("A c b a k rho")
S, beta, e = symbols("S beta e")
D = A*X - Y + b*X**2 + a*rho**2*X*Y - k*rho**3*Y**2
N = X*(c + X + Y)
M = Matrix([[sqrt(3)/2, 0], [sqrt(3)/4, Rational(3, 4)]])
XX, YY = M*Matrix([x, y])
raw = (2/sqrt(3))*M.inv()*Matrix([D, N]).subs({X: XX, Y: YY})
half = Rational(1, 2)


def pullback_and_charts():
    p = ((2*A-1)*x/sqrt(3) - y + (b+a*rho**2/2-k*rho**3/4)*x**2
         + sqrt(3)*(a*rho**2-k*rho**3)*x*y/2 - 3*k*rho**3*y**2/4)
    q = 4*c*x/3 + sqrt(3)*x**2 + x*y - p/sqrt(3)
    same(raw[0], p, "first component, original time")
    same(raw[1], q, "second component, original time")
    base = {A: 1, b: 1, c: 1, rho: 0}
    same(p.subs(base), x/sqrt(3)-y+x**2, "base P")
    same(q.subs(base), x+y/sqrt(3)+2*x**2/sqrt(3)+x*y, "base Q")
    same(D.subs(X, 0), -Y*(1+k*rho**3*Y), "equilibria on X=0")
    same(D.subs(Y, -c-X), X**2+2*X+c+(A-1)*X+(b-1)*X**2
         -a*rho**2*X*(c+X)-k*rho**3*(c+X)**2, "other nullcline")
    B = M.inv()*Matrix([0, -1/(k*rho**3)])
    same(B[0], 0, "abscissa of B")
    same(B[1], -4/(3*k*rho**3), "ordinate of B")

    xi, w = symbols("xi w")
    P = xi**3 + beta*xi**2 - a*xi + k
    kk = e**2+e**4
    same(P.subs({beta: 1-2*e, a: 2*e-kk, k: kk}),
         (1+xi)*((xi-e)**2+e**4), "factored cubic")
    for sigma in (1, -1):
        # Directly differentiate xi=X/(rho Y), w=sigma/(rho^2 Y).
        point = {X: sigma*xi/(rho*w), Y: sigma/(rho**2*w), b: 1-beta*rho}

        def clock(f):
            return rho*w*(diff(f, X)*D+diff(f, Y)*N).subs(point)

        dx = cancel(clock(X/(rho*Y)))
        dw = cancel(clock(sigma/(rho**2*Y)))
        ell = 1-A*rho*xi+c*rho**2*xi**2
        B = 1+rho*xi+sigma*c*rho**2*w
        same(dx, -sigma*rho*P-ell*w, f"xi' {sigma}")
        same(dw, -sigma*xi*w*B, f"w' {sigma}")
        same(rho*dw/(w*dx), xi*B/(P+sigma*ell*w/rho), f"Q_xi {sigma}")
        same((xi*dx-sigma*dw)*w/dw,
             (rho*P+sigma*(ell-B)*w)/B, f"fast energy {sigma}")
    print("PASS pullback, both nullclines, both signed clocks and energies")


def conic_and_transport():
    # Keep a,k,beta,S independent. Only the relations causing cancellation
    # are imposed. Differentiate the actual quadratic W before comparison.
    T = a-2*S
    lam = (4*c+12)*S-(c+6)*a
    bb = 1-beta*rho
    H = bb-half
    g = c/(2*bb)
    Dn = D.subs({A: 1/(2*H)+lam*rho**2, b: bb})
    D0 = X-Y+X**2
    d = (c+1)/2
    V, p = Y+d, 1+X**2
    W0 = V-p/2
    R = -S*(Y+c)**2+T*((2*Y+c)*X+6*Y+9*c/2)
    J = 2*T*(2*X+Y)
    W = Y-H*X**2+g-rho**2*R
    same(diff(R, X)*D0+diff(R, Y)*N-2*X*R+J*W0,
         -X**2*(lam+a*Y), "second-order cancellation")
    E = (2*beta*X**2*(lam+a*Y)+2*H*k*X*Y**2
         -diff(R, X)*(Dn-D0)/rho-2*beta*X*R-J*(W-W0)/rho)
    dotW = diff(W, X)*Dn+diff(W, Y)*N
    same(dotW, (2*bb*X+rho**2*J)*W+rho**3*E, "exact conic residual")
    U = W/(rho**2*V**2)
    G = 2*(bb-1)*X+rho**2*J-2*X*(X+(c-1)/2)/V
    same(diff(U, X)*Dn+diff(U, Y)*N, G*U+rho*E/V**2, "U transport")
    L, w = symbols("L w")
    z = rho**2*w
    for sign in (-1, 1):
        v = sign*rho*L
        port = {X: v/z, Y: 1/z}
        r2 = -S*(1+c*z)**2+T*((2+c*z)*v+6*z+9*c*z**2/2)
        same(z**2*R.subs(port), r2, f"section polynomial {sign}")
        chartU = (w-H*L**2+g*rho**2*w**2-r2)/(1+d*z)**2
        same(U.subs(port), chartU, f"section coordinate {sign}")

    n = symbols("n", positive=True)
    fc = (X**2+2*X+c)/2
    K = -4*X*(X+(c-1)/2)/(p*fc)
    same(D0, fc-W0, "finite speed")
    same(K, 2*X/fc-4*X/p, "kernel")
    primitive = 2*log(((X+1)**2+n**-2)/p)-4*n*atan(n*(X+1))
    same(diff(primitive, X), K.subs(c, 1+n**-2), "gain primitive")
    print("PASS conic cancellation, exact transport, section conversion and gain")


def exact_field(n):
    """Optional output of all coefficients as elements of Q(sqrt(3))."""
    if n < 1:
        raise ValueError("n must be positive")
    eps = Rational(1, 2**(12*n))
    rr, cc = eps**32, 1+Rational(1, n*n)
    bb, kk = 1-(1-2*eps)*rr, eps**2+eps**4
    aa = 2*eps-kk
    lam = (4*cc+12)*eps**2/32-(cc+6)*aa
    pars = {b: bb, k: kk, a: aa, A: 1/(2*bb-1)+lam*rr**2, c: cc, rho: rr}
    for name, component in zip(("P", "Q"), raw):
        poly = Poly(component.subs(pars), x, y, domain="EX")
        for term in (1, x, y, x*x, x*y, y*y):
            print(name, term, "=", poly.coeff_monomial(term))


# The rest of the checks are rational inequalities, not floating-point
# comparisons of nearly equal coefficients. Use the largest e only after
# reducing each bound to a sum of nonnegative powers with positive weights.
emax = F(1, 4096)
rmax = emax**32
L = 256
tiny = F(1, 1000)


def elementary_bounds():
    # 2*atanh(1/3) = log(2). Majorize the omitted series geometrically.
    t = F(1, 3)
    lo = 2*(t+t**3/3)
    hi = lo+2*t**5/(5*(1-t*t))
    check(F(69,100) < lo < hi < F(7,10), "log(2) bounds")
    # pi/4 = atan(1/2) + atan(1/3), alternating Taylor bounds.
    args = (F(1, 2), F(1, 3))
    pi_lo = 4*sum(u-u**3/3 for u in args)
    pi_hi = pi_lo+4*sum(u**5/5 for u in args)
    check(16*hi < 4*pi_lo < 4*pi_hi < 19*lo, "bounds on 4*pi")
    # n/64^n decreases. Hence sqrt(e)*log(1/e) <= 12*log(2)/64.
    check(12*hi/64 < 1, "log(1/e) <= e^(-1/2)")
    check(2*emax < tiny and 20*tiny+8*tiny < 1, "a,k,S,T,lambda")
    check(2/(1-2*rmax)+rmax < 4, "bound for (A-1)/rho")
    check(3 < 2**2 and 8**2 < 3*5**2, "sqrt(3) < 2 and 8/sqrt(3) < 5")
    check(6*emax**30 < F(2,3), "coefficient margin times n^2")
    print("PASS elementary bounds for the scales and the exponential")


def passage_bounds():
    E, R = emax, rmax
    check((1+4*R)*L+2*R*L**2 < 1000, "ell and B")
    check((1+L)*((L+E)**2+E**4) < 2*L**3, "cubic in both boxes")
    # |ell w/(rho P)| <= 2 e^28 up to the first hit or r=1/2.
    check((1-1000*R)/(1+2*E**28) > F(99,100), "action factor, lower")
    check((1+1000*R)/(1-2*E**28) < F(101,100), "action factor, upper")
    check((1+E/8)*(1+E**2) <= 2, "P/e^2 up to e/8")
    check(2*(1+E+E**2) <= 4, "P/e^4 on [e,e+e^2]")
    check(4+E**2 <= 5 and 32*E < F(1,2), "P(-x)/x^2 on [e,32e]")
    check(F(99,256) > F(101,1024), "no exit at e/32 or earlier")
    check(99*F(69,100) > F(101,2), "r(e/2) < 32e")
    check(F(99,4) > 202*F(1,64), "r(2e) > 1/2, after multiplying by e")
    check(2*E**30 < F(1,2) and 2*R < F(1,4), "strict strip barriers")
    check((2*L**3+2000*L**2)/(1-1000*R) < 10**9, "energy derivative")
    check(16*E+64*F(1,64) < 100, "e log(L^2/h)")
    check(10**11*E**23 < 1, "total energy error / e^8")
    check(E**62+E**6 < F(1,2048), "upper fast arcs avoid xi=0")
    check(F(1,2)*L**2-F(25,32)-2*E**8 > F(1,3)*L**2,
          "upper heights and X0")
    check(2+R**2+2*E**8 < 4, "lower box first-exit bound")
    # u>=2e: energy loss <=2e^8, and rho*|P|/u^2 <= e^30*L^3/2.
    check(2*E**6 < F(1,2), "lower central strip w >= u^2/4")
    check((1-1000*R)/4-E**30*L**3/2 > F(1,8), "lower central speed")
    check(2*E**2+2*E**8 < F(1,8) and 2-2*E**8 > F(25,32),
          "fast radii f(2e) < 1/2 and f(2) > 5/4")
    check(E**30 < 1 and (1+E**2)*R < 1, "h < w_B < e^2")
    print("PASS two small-height passages, fast arcs and lower sign change")


def outer_bounds():
    E, R = emax, rmax
    # Section error. Here z is the maximum chart height, v bounds |v|.
    z, v = R**2*L**2, R*L
    r_err = tiny*(4*z+4*z*z+(2+2*z)*v+6*z+9*z*z)
    r_der = tiny*R**2*(4+8*z+2*v+6+18*z)
    num_err = R*L**2+2*R**2*L**4+r_err
    num_der = 4*R**2*L**2+r_der
    check(num_err+3*z*(L**2+1) < 10**12*R, "port value")
    check(num_der+3*z+3*R**2*(L**2+1+num_err) < 10**12*R,
          "port derivative")
    check(10**12*E**24 < 1, "port errors / e^8")
    check(E**2/32+F(25,32)+3*E**8 < 1, "initial |U_L|")

    # p>=1, |X|<=sqrt(p), |Y|<=2p, |X|<=4/(rho L).
    bnd = F(5,L)
    check((R*L)**2+16 < 25, "rho sqrt(p) <= 5/L")
    check(tiny*(16+6+12+9) < 1, "R / p^2")
    check(6*tiny < 1 and 8*tiny < 1, "R_X and J divided by p")
    check(1+1/(1-R) < 3, "W-W0 linear coefficient")
    check(3*R+9*bnd**2 < F(1,100), "strict V/p bounds")
    check(5+2*bnd+4*bnd**2 < 10, "D-D0 divided by rho p")
    check(4*(13*R+9*bnd**2) < F(1,2), "D outside |X|<4")
    check(6*(13*E**30+153*E**62) < F(1,2), "D on |X|<=4")
    check(6+4+10+2+3+bnd < 100, "E divided by p^(5/2)")
    check(2+20*3 < 100 and 1+20*9 < 200, "G-G0")
    # Coefficients of rho/sqrt(p) and rho^2 after factoring n^4.
    check(8*(12*100+360*13)+100*12*16 < 10**7, "transport, first term")
    check(8*(12*200+360*9) < 10**7, "transport, second term")
    check(2*(2*E+32*F(1,64)) < 100, "2e log(3/rho)")
    check(10**7*(100+2*E) < 10**10 and 10**10*E**19 < 1,
          "integral majorant / e^8")
    check(2+2*E**8 < 3, "strict |U| bound")
    check(2*(R*L)**2 < F(1,100), "outer tail conversion to Y/X^2")
    check(68*R*L < 1-1000*R, "negative port orientation")
    check(2*E**2+80*L*E**26 < 1, "finite return error / e^6")
    check(5+3*R+9*R**2 < 10 and 30*E**30 < 1, "no third equilibrium")
    print("PASS port conversion, tube, integrable error, return and equilibria")


def upper_signs():
    E = emax
    check(6*E**2 < 1, "error budget for displacement")
    m_hi = F(1, 2**16)
    # Signed lower margins after division by e^2. The last expression
    # keeps the full negative constant before using e <= E.
    margins = ((1-m_hi)/32-F(1,128)-2*E**4,
               F(1,8)-F(1,32)-512*m_hi-2*E**4,
               -2+F(32,8)-2*E**4,
               (F(1,8)-F(25,32)*m_hi)/E**2-F(1,32)-2*E**4)
    for u, sign, margin in zip(("e/8", "e/2", "2e", "1/2"), "+-+-", margins):
        check(margin > F(1,64), f"displacement margin at {u}")
        print(f"PASS {u:>3}   {sign} D/e^2 >= {margin} > 1/64")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=int, metavar="N",
                        help="also print the twelve exact coefficients at n=N")
    args = parser.parse_args()
    pullback_and_charts()
    conic_and_transport()
    elementary_bounds()
    passage_bounds()
    outer_bounds()
    upper_signs()
    if args.field is not None:
        exact_field(args.field)

