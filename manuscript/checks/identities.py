"""Offline algebra checks for the proof. Run with python3 -B checks/identities.py.

Symbols representing functions and their jets are independent until an
explicit derivative rule or constraint is applied. No numerical integration
or sign inference from floating-point samples enters these tests.
"""
from sympy import (
    Matrix, Poly, Rational as R, atan, cancel, diff, exp, log,
    pi, sqrt, symbols,
)

count = 0


def require(statement, label):
    global count
    if not statement:
        raise ArithmeticError(label)
    count += 1


def zero(value, label):
    remainder = cancel(value)
    require(remainder == 0, f"{label} residual {remainder}")


def derivative(expression, velocities):
    return sum(diff(expression, key)*value for key, value in velocities.items())


def quadratic_field(X, Y, A, C, mu1, mu2, mu3):
    return Matrix([A*X-Y+X**2+(mu2+mu3)*X*Y+mu1*Y**2,
                   C*X+X**2+X*Y+mu3*Y**2])


def chart(v, z, A, C, mu1, mu2, mu3):
    speed = v**3-mu2*v-mu1+(1-A*v+C*v**2)*z
    vertical = mu3+v+v**2+C*v*z
    return -speed, -z*vertical


def geometry():
    x, y, X, Y, v, z = symbols("x y X Y v z")
    lam = 1/sqrt(3)
    curve = x**2/2-lam*x-(1+lam**2)/2
    field = Matrix([lam*x-y+x**2, x+lam*y+2*lam*x**2+x*y])
    zero(field[1]-diff(curve, x)*field[0]-2*x*(y-curve), "invariance")
    zero(field[0].subs(y, curve)-(x+2*lam)**2/2, "parabolic speed")
    zero(curve.subs(x, -2*lam)-R(2, 3), "marked vertex")
    linear = Matrix([[sqrt(3)/2, 0], [sqrt(3)/4, R(3, 4)]])
    xx, yy = linear*Matrix([x, y])
    base = quadratic_field(X, Y, 1, 1, 0, 0, 0)
    for value in linear*field/(2/sqrt(3))-base.subs({X: xx, Y: yy}):
        zero(value, "canonical vector field and positive time")
    zero(yy.subs(y, curve)-(xx**2-1)/2, "canonical curve")
    zero(xx.subs(x, -2*lam)+1, "canonical vertex")

    A, C, mu1, mu2, mu3 = parameters = symbols("A C mu1 mu2 mu3")
    general = quadratic_field(X, Y, *parameters)
    directions = [Matrix(h) for h in [(1, 0), (0, 1), (X, 0), (Y, 0), (0, X), (0, Y)]]
    columns = [base.jacobian([X, Y])*h-h.jacobian([X, Y])*base for h in directions]
    columns += [base]+[general.diff(p) for p in parameters]
    matrix = Matrix([[Poly(f[i], X, Y).coeff_monomial(m) for f in columns]
                     for i in (0, 1) for m in (1, X, Y, X**2, X*Y, Y**2)])
    zero(matrix.det()-3, "full twelve-dimensional slice")
    dx, dy = general.subs({X: v/z, Y: 1/z})
    dv, dz = chart(v, z, *parameters)
    zero(z**2*(dx-v*dy)-dv, "positive chart time, v")
    zero(-z**3*dy-dz, "positive chart time, z")
    dv0, dz0 = chart(v, z, 1, 1, 0, 0, 0)
    null = -v**3/(1-v+v**2)
    zero(dv0.subs(z, null), "nullcline at infinity")
    zero(dz0.subs(z, null)-v**4/(1-v+v**2)**2, "multiplicity four")
    zero((v**2-z**2-2*z).subs(z, sqrt(1+v**2)-1), "parabola in chart")
    u, W = symbols("u W")
    du, dy = base.subs({X: u-1, Y: W-u})
    zero(du-u**2+W, "weak equation in Appendix A")
    zero(du+dy-u**2-(u-2)*W, "strong equation in Appendix A")
    print("PASS field, parabola, slice determinant, chart and finite origin")


def finite_equilibria():
    """Equation (2.2) at mu=0, including the double-root locus in Section 2.1."""
    X, Y, A, C = symbols("X Y A C")
    dx, dy = quadratic_field(X, Y, A, C, 0, 0, 0)
    zero(dy-X*(C+X+Y), "finite nullclines")
    on_line = dx.subs(Y, -C-X)
    zero(on_line-(X**2+(A+1)*X+C), "equilibrium equation off X=0")
    zero(on_line.subs(C, (A+1)**2/4)-(X+(A+1)/2)**2, "double root")
    print("PASS finite equilibrium equation and double root at zero drift parameters")


def scalar_graphs():
    y, phi, M, ell, S, R0 = symbols("y phi M ell S R0")
    m = M/(ell*phi)
    N = (R0-S*M/ell)/(ell*phi)
    graph = phi*y*(R0+S*phi*y)/(M+ell*phi*y)
    zero(graph/phi-y*S/ell-y*N/(y+m), "scalar reduction")

    v, gamma, A, C, mu1, mu2 = symbols("v gamma A C mu1 mu2")
    polynomial = v**3-mu2*v-mu1
    ell = 1-A*v+C*v**2
    q = 1+v+gamma
    m1 = v**2+v*gamma+gamma**2-mu2
    # At N=0 this residual vanishes. Keep it explicit in the two identities.
    residual = (v-gamma)*q-C*v*polynomial/ell
    zero(polynomial*(1-m1*C*v/(ell*q))-polynomial.subs(v, gamma)
         -m1*residual/q, "constant coefficient")
    dm = derivative(polynomial/(ell*phi), {v: 1, phi: phi*C*v/ell})
    alpha1 = mu2-3*gamma**2
    bracket = alpha1+polynomial/ell*(-A+3*C*v/q)
    zero(-dm*ell*phi-bracket+3*(v+gamma)*residual/q, "odd coefficient")
    zero(sqrt(2)**3-2*sqrt(2), "base cubic coefficient")

    a, j, b, J = symbols("A A1 b J")
    D = y+a
    flow = {y: y/D, a: j, J: -y*J/D**2}
    zero(derivative(y*J, flow)/(y*J)-a/D**2, "log of first variation")
    zero((1+b)/D-derivative(D, flow)/D+(j-b)/D-a/D**2, "slope primitive")
    zero(diff((j-b)/D, y)*y*J+(j-b)*y*J/D**2, "integral variation")
    print("PASS scalar graphs, coefficient dictionary and slope integrals")


def common_phase():
    a, b, w, y, t, i = symbols("a b w y t I")
    i0 = -log(w)+log(1-b*w/(1-b))/b
    w_i = -w*(1-b*w/(1-b))/(1+w)
    zero(diff(i0,w)*w_i-1, "phase inverse")
    zero(w_i.subs(b,0)*diff(-log(w)-w,w)-1, "b=0 inverse")
    u = exp(b*(t+i))
    s = a*(u-1)/b + y/(1-b)
    zero(derivative(s, {t:1, y:y})-a-b*s-y, "affine ODE")
    zero(s.subs({u:1-b*w/(1-b), y:a*w}), "affine entry")
    v = diff(s,i)
    zero(v-a*u, "affine first variation")
    zero(diff(v,i)/v-b, "affine log slope")
    zero(y+a+b*s-v-y/(1-b), "affine lag")
    s0 = a*(t+i)+y
    zero(s0.subs({t:log(w),i:-log(w)-w,y:a*w}), "b=0 entry")
    zero(derivative(s0,{t:1,y:y})-a-y, "b=0 ODE")
    print("PASS common phase and exact affine reference, including b=0")


def variations():
    s, y, a, j, j2, j3, v, v2, v3 = symbols("s y A A1 A2 A3 V V2 V3")
    # v2 and v3 are ordinary second and third phase derivatives of s.
    phase = {s:v, a:j*v, j:j2*v, j2:j3*v, v:v2, v2:v3}
    time = {s:a+y, y:y, a:j*(a+y), j:j2*(a+y), j2:j3*(a+y)}
    time[v] = derivative(time[s],phase)
    time[v2] = derivative(time[v],phase)
    time[v3] = derivative(time[v2],phase)
    p, z = v2/v, a+y-v
    g = p-j
    q = derivative(g,phase)
    zero(time[v]-j*v, "V dot")
    zero(derivative(z,time)-j*z-y, "lag dot")
    zero(derivative(p,time)-j2*v, "P dot")
    zero(derivative(z,phase)+v*g, "lag phase")
    zero(derivative(g,time)+j2*z, "g dot")
    zero(derivative(q,time)+j3*v*z-j2*v*g, "Q dot")
    L, eta = symbols("L eta")
    rho = (a+y)/s
    time[L] = eta*L*rho
    e0, e1, e2 = z/y, s*g/(L*y), s**2*q/(L*v*y)
    zero(derivative(e0,time)+(1-j)*e0-1, "scaled row 0")
    zero(derivative(e1,time)+(1-(1-eta)*rho)*e1+s*j2*e0/L, "scaled row 1")
    zero(derivative(e2,time)+(1+j-(2-eta)*rho)*e2+s**2*j3*e0/L-s*j2*e1,
         "scaled row 2")
    # Implicit cut t=t(I) with total t derivatives l1,l2,l3.
    l1, l2, l3 = symbols("l1 l2 l3")
    D = y+a
    at_cut = {key:phase.get(key,0)+l1*time.get(key,0)
              for key in phase.keys() | time.keys()}
    at_cut.update({l1:l2, l2:l3})
    cut1 = v+D*l1
    cut2 = derivative(cut1,at_cut)
    cut3 = derivative(cut2,at_cut)
    vc = -D*l1
    v2c = -cut2.subs({v2:0,v:vc})
    v3c = -cut3.subs({v3:0,v2:v2c,v:vc})
    hit = {v:vc,v2:v2c,v3:v3c}
    gc = y*l1/D+l2/l1-j*(1+l1)
    qc = derivative(gc,{y:y*l1,l1:l2,l2:l3})+j2*D*(1+l1)*l1
    zero(z.subs(hit)-D*(1+l1), "inner moving lag")
    zero(g.subs(hit)-gc, "inner moving g")
    zero(q.subs(hit)-qc, "inner moving Q from implicit third derivative")
    print("PASS full third-order phase transport, scaling and moving inner cut")


def terminal():
    # At a terminal section, total d/dzeta is partial_zeta + t' partial_t.
    y, a, j, j2, M, R1, R2, O1, O2, O3 = symbols("y A A1 A2 M R1 R2 O1 O2 O3")
    D = y+a
    t1 = -M/D
    fixed = {M:M*R1, R1:R2, a:j*M, j:j2*M}
    time = {M:j*M, R1:j2*M, y:y, a:j*D, j:j2*D, O1:y*O2, O2:y*O3}
    total = {q:fixed.get(q,0)+t1*time.get(q,0) for q in fixed.keys() | time.keys()}
    k0 = j-y/D
    k = k0+1+y*O2/O1
    # dk/dt on the terminal section keeps A and A' fixed there.
    kt = derivative(k,{y:y,O1:y*O2,O2:y*O3})
    t2 = t1*(R1+k0*t1)
    zero(total[a],"terminal A frozen")
    zero(total[j],"terminal slope frozen")
    zero(derivative(t1,total)-t2,"implicit terminal time twice")
    G1 = O1*y*t1
    G2 = derivative(G1,total)
    G3 = derivative(G2,total)
    RG = R1+k*t1
    RG1 = R2+j2*M*t1+kt*t1**2+k*t2
    zero(G2/G1-RG,"terminal observer log slope")
    zero(G3/G1-(G2/G1)**2-RG1,"terminal observer log slope derivative")
    v, p, q, g1, g2, g3 = symbols("V P Q g1 g2 g3")
    v2, v3 = v*p, v*(p**2+j2*v+q)
    h1, h2, h3 = g1*v, g2*v**2+g1*v2, g3*v**3+3*g2*v*v2+g1*v3
    r = g2/g1
    r1 = g3/g1-r**2
    zero(h2/h1-(p+v*r),"K")
    zero(h3/h1-(h2/h1)**2-(v*j2+q+v*p*r+v**2*r1),"K derivative")
    print("PASS terminal event through order three and physical composition")


def bounds():
    ep, alpha = R(1,64), R(1,256)
    rho = ep+alpha
    require(1-ep > R(3,4), "damping 0")
    require(1-R(3,2)*rho > R(3,4), "damping 1")
    require(1-ep-R(5,2)*rho > R(3,4), "damping 2")
    require(6/(1-ep) < 8 and 2-8*alpha > 0, "positive terminal test")
    require(4/R(3,4) < 6, "terminal error envelope")
    require(6*alpha < R(1,32), "relative variation")
    require(R(1,8)-6*alpha > R(1,16), "curvature reserve")
    for j in (2,3):
        require(R(3,2)-j+(j-1)*ep < 0, f"observer integral {j}")
    require(ep < R(1,2) and 2*ep < R(3,2), "endpoint powers")
    s, b, d, c = symbols("s b d chi", positive=True)
    L = d/sqrt(s)+sqrt(s)
    zero(s*diff(L,s)/L-(s-d)/(2*(s+d)), "weight logarithmic derivative")
    for i in (-1,1):
        A = b*s+i*(-d*sqrt(s)+c*s**R(3,2))
        zero(i*s*diff(A,s,2)-d/(4*sqrt(s))-3*c*sqrt(s)/4, "second Taylor row")
        zero(i*s**2*diff(A,s,3)+3*d/(8*sqrt(s))+3*c*sqrt(s)/8, "third Taylor row")
    print("PASS damping, curvature margins and terminal exponents")


def model():
    e, x, h, d, r = symbols("epsilon x h d r", positive=True)
    k = R(3, 2)
    p = (x+1)*(x-e)*(x-k*e)
    an, ap, ab = -1/((1+e)*(1+k*e)), -2/(1+e), 3/(1+k*e)
    zero(x/p-an/(x+1)-ap/(x-e)-ab/(x-k*e), "action partial fractions")
    zero(an+ap+ab, "total residue")
    zero(3*ap+2*ab+3*e/((1+e)*(1+k*e)), "log h coefficient")
    # Exponentiate the regular part of the logarithmic balance at h=0.
    regular = (1/(1-r))**(-1)*(d/r)**(-2)*((k-1)/r)**3
    zero(regular-(1-r)/(8*r*d**2), "limiting balance")
    u = h**2-d*h**3
    kappa = h**4/2-R(101, 100)*h**5
    scaled = (kappa-u**2/2+2*h**5*r**2/2)/h**5
    zero(scaled-(d-h*d**2/2+r**2-R(101, 100)), "scaled displacement")

    sign = (1-r)/(8*r)-(R(101, 100)-r**2)**2
    zero(sign+(10000*r**5-20200*r**3+11451*r-1250)/(10000*r), "sign polynomial")
    for test, expected in zip((R(1,20), R(1,2), R(49,50), R(999,1000)), (1,-1,1,-1)):
        require(expected*sign.subs(r, test) > 0, f"sign at {test}")
    phi = sqrt((1-r)/(8*r))+r**2-R(101, 100)
    zero((diff(phi, r)-2*r)**2-1/(32*r**3*(1-r)), "squared slope term")
    zero(diff(r**5*(1-r), r)-r**4*(5-6*r), "turning points")
    require(R(5,6)**5/6 == R(3125,46656) > R(1,128), "maximum")
    print("PASS model residues, scale, four rational signs and critical points")


def realization():
    x, y, rho, e, A, C = symbols("xi eta rho epsilon A C")
    k = R(3, 2)
    p = (x+1)*(x-e)*(x-k*e)
    gamma = (1-(1+k)*e)*rho/3
    alpha0 = -k*e**2*rho**3
    alpha1 = ((1+k)*e-k*e**2)*rho**2
    mu3 = -gamma-gamma**2
    mu2 = alpha1+3*gamma**2
    mu1 = alpha0-alpha1*gamma-2*gamma**3
    v = gamma+rho*x
    zero(v**3-mu2*v-mu1-rho**3*p, "chosen cubic")
    dv, dz = chart(v, rho**2*y, A, C, mu1, mu2, mu3)
    zero(dv/rho**2+rho*p+(1-A*v+C*v**2)*y, "rescaled xi")
    zero(dz/rho**3+y*(x*(1+2*gamma+rho*x)+C*rho*v*y), "rescaled eta")

    B, Z, P, ell = symbols("B Z P ell")
    dx, dy = -rho*P-ell*y, -y*(x*B+Z*y)
    fast = -(rho*x*P+x*y*(ell-B)-Z*y**2)/(x*B+Z*y)
    zero((dy-x*dx)*y/dy-fast, "fast height clock")
    zero(rho*dy/(y*dx)-(x*B+Z*y)/(P+ell*y/rho), "thin passage")
    q, z = symbols("q z")
    for side in (-1, 1):
        vs = gamma+side*q
        pscaled = rho**3*p.subs(x, side*q/rho)
        dv, dz = chart(vs, z, A, C, mu1, mu2, mu3)
        outer = z*(q*(1+2*gamma+side*q)+side*C*vs*z)/(pscaled+(1-A*vs+C*vs**2)*z)
        zero(side*dz/dv-outer, f"outer graph, sign {side}")
    F = z*(B+Z*z)/(P+ell*z)
    zero(diff(F,z)-(B*P+2*Z*P*z+Z*ell*z**2)/(P+ell*z)**2, "outer first derivative")
    zero(diff(F,z,2)-2*P*(Z*P-B*ell)/(P+ell*z)**3, "outer second derivative")
    print("PASS cubic realization, the two clocks and both outer graphs")


def finite_gain():
    X, Y, v, z, A = symbols("X Y v z A")
    K = symbols("K", positive=True)
    c = 1+K
    dx, dy = quadratic_field(X, Y, A, c, 0, 0, 0)
    W = Y-(X**2-c)/2
    f = ((X+1)**2+K)/2
    zero(dy-X*dx-2*X*W-(1-A)*X**2, "transverse equation")
    zero(dx.subs({A: 1, Y: (X**2-c)/2})-f, "finite speed")
    Wraw = W.subs({X: v/z, Y: 1/z})
    zc = v**2/(1+sqrt(1+c*v**2))
    zero(Wraw.subs(z, zc), "organizing height")
    zero(diff(Wraw, z)-(v**2-z)/z**3, "section conversion")
    log_E = 2*log((X+1)**2+K)-4*atan((X+1)/sqrt(K))/sqrt(K)
    zero(diff(log_E, X)-2*X/f, "fundamental solution")
    gain = exp(-4*pi/sqrt(K))
    zero(diff(gain, K)-2*pi*gain/K**R(3,2), "derivative of gain")
    zero(2*((gain/2)**R(2,5))**R(5,2)-gain, "calibration")
    print("PASS outer variation, conversion and gain calibration")


if __name__ == "__main__":
    geometry()
    scalar_graphs()
    common_phase()
    variations()
    terminal()
    bounds()
    model()
    realization()
    finite_gain()
    finite_equilibria()
    print(f"PASS {count} exact checks. Analytic arguments are in the paper.")
