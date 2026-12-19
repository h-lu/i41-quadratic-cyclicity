"""Exact local calculations for the comparisons in Sections 1 and C.7.

Start from the two components of (C.2) used in four_cycles.py. Keep k and
epsilon independent until the discriminant is factored. The topological
arguments and the return domains are analytic. No external theorem is tested.
"""
from sympy import Function, Matrix, Poly, Rational, diff, discriminant, symbols

from four_cycles import (
    A, D, N, X, Y, a, b, c, check, e, emax, k, raw, rho, rmax, same, x, y,
)


def ray_and_focus():
    # The limit of the pullback is the original field (1.1).
    base = raw.subs({A: 1, b: 1, c: 1, rho: 0})
    t = symbols("t")
    lam = 3**Rational(-1, 2)
    parabola = x**2/2-lam*x-(1+lam**2)/2
    hit = parabola.subs(x, 0)
    same(hit, -Rational(2, 3), "ray intersection")
    same(base[0].subs({x: 0, y: hit}), Rational(2, 3), "crossing speed")
    jac = base.jacobian((x, y)).subs({x: 0, y: 0})
    same(jac.charpoly(t).as_expr(), (t-lam)**2+1, "focus at the origin")
    print("PASS original ray, crossing speed and focus eigenvalues")


def affine_chart():
    # Compute det DQ before changing coordinates as a separate check.
    quadratic = Matrix([D-A*X+Y, N-c*X])
    determinant = quadratic.jacobian((X, Y)).det()
    remainder = b-a*rho**2-k*rho**3
    same(determinant, 2*remainder*X**2+2*k*rho**3*(X+Y)**2,
         "original leading Jacobian")
    field = Matrix([D, N]).subs({b: 1-(1-2*e)*rho, a: 2*e-k})
    d = 1+2*e*rho
    s = rho*(d+k*rho)
    ell = A+c*rho
    h = (1+rho*ell)/s
    z = X+rho*Y
    chart = Matrix([d*z-s*Y+ell-d*h, z+h])
    jac = chart.jacobian((X, Y))
    same(jac.det(), s, "affine determinant")
    dx, dy = jac*field
    same(dy, d*z**2-s*z*Y+ell*z-(1+rho*ell)*Y, "Z equation")
    g = h*(d-ell*k*rho**2)/s
    same(dy, chart[0]*chart[1]+g, "second equation of (C.22)")
    same(dx, d*dy-s*N, "first equation before substitution")
    same(chart[1].subs({X: 0, Y: 0}), h, "upper ordinate")
    same(chart[1].subs({X: 0, Y: -1/(k*rho**3)}),
         -(d-ell*k*rho**2)/(s*k*rho), "lower ordinate")
    linear = field.jacobian((X, Y))
    at_origin = linear.subs({X: 0, Y: 0})
    same(at_origin.trace(), A, "trace at O")
    same(at_origin.det(), c, "determinant at O")
    same(linear.det().subs({X: 0, Y: -1/(k*rho**3)}),
         1/(k*rho**3)-c, "determinant at O minus")

    # Translation contributes only affine terms. Read the leading pair in
    # new variables from the inverse linear substitution, not from (C.23).
    inv = jac.inv()*Matrix([x, y])
    part = Poly(dx.subs({X: inv[0], Y: inv[1]}), x, y)
    q, B, C = [part.coeff_monomial(term) for term in (x*x, x*y, y*y)]
    same(s*q, rho*(1-rho), "s q")
    same(s*B, rho**2*(2*e*d+k*(d+1-2*rho)), "s B")
    same(s*C, -k*rho**2*(d+k*rho**2), "s C")
    same(s*(1-q), rho**2*(1+2*e+k), "q below one")
    leading = Matrix([q*x**2+B*x*y+C*y**2, x*y])
    transformed = leading.jacobian((x, y)).det()
    same(transformed, 2*(q*x**2-C*y**2), "leading Jacobian")
    same(transformed.subs({x: d*z-s*Y, y: z}),
         determinant.subs({b: 1-(1-2*e)*rho, a: 2*e-k}),
         "invariance under linear conjugacy")
    r = symbols("r")
    oblique = (leading[0]-x*leading[1]).subs({x: r, y: 1})
    disc = discriminant(oblique, r)
    same(disc, B**2+4*(1-q)*C, "oblique discriminant")
    same(disc, 4*rho**2*(e**2-k), "discriminant before specifying k")
    same(disc.subs(k, e**2+e**4), -4*rho**2*e**4, "one real direction")

    # Use the bounds from (C.1), including |A-1| <= 4 rho and 1 < c <= 2.
    R = rmax
    K = emax**2+emax**4
    check(1-4*R > 0 and 1+6*R < 2, "0 < A <= ell < 2")
    check((1+4*R)**2 < 4, "A squared below 4c")
    check(1-2*R > 0, "1-rho and d+1-2rho positive")
    check(1-2*K*R**2 > 0, "d-ell*k*rho^2 positive")
    check(2*K*R**3 < 1, "other determinant positive")
    check(1-R-2*emax*R**2-K*R**3 > 0, "original determinant positive definite")
    # In contrast, (6.5) gives a cubic with three distinct real roots.
    p = (r+1)*(r-e)*(r-3*e/2)
    same(discriminant(p, r), (e*(1+e)*(1+3*e/2)/2)**2,
         "positive discriminant of the cubic in (6.5)")
    print("PASS (C.22)-(C.23), equilibria, leading Jacobian and discriminant")


def normalization_and_return():
    q, B, C, u, v = symbols("q B C u v", positive=True)
    # Damping roots -u, v fix the linear x coefficient and the constant g.
    d, g = B*(u-v), B*u*v/(1+2*q)
    E, J = symbols("E J")
    field = Matrix([q*x*x+B*x*y+C*y*y+d*x+E*y+J, x*y+g])
    damping = field.jacobian((x, y)).trace().subs(x, -g/y)
    same(y*damping, B*(y+u)*(y-v), "damping numerator")
    scale = u*B
    normalized = field.subs({x: scale*x, y: u*y})
    dx, dy = normalized[0]/scale**2, normalized[1]/(scale*u)
    same(Poly(dx, x, y).coeff_monomial(x*y), 1, "normalized mixed term")
    same(Poly(dx, x, y).coeff_monomial(x), 1-v/u, "normalized linear term")
    same(dy, x*y+(v/u)/(1+2*q), "normalized second equation")
    same((y*damping).subs(y, u*y)/(B*u**2), (y+1)*(y-v/u), "scaled roots")

    # Endpoint error after division by epsilon^2. This tests orientation,
    # not a derivative estimate obtained by differentiating (C.12).
    loss = ((2*e)**2-(e/2)**2)/2
    same(loss, 15*e**2/8, "middle interval height difference")
    check(6*emax**6 < Rational(15, 8), "strict drop across middle interval")
    t = symbols("t")
    U, P = Function("U_R")(t), Function("P")
    displacement = U-P(U)
    same(1-diff(displacement, t)/diff(U, t), diff(P(U), U), "multiplier sign")
    print("PASS damping normalization, middle interval margin and return chain rule")


if __name__ == "__main__":
    ray_and_focus()
    affine_chart()
    normalization_and_return()
