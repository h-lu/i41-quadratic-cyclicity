"""Optional numerical example for (6.2)–(6.4), at c = 101/100.

This evaluates the fixed-epsilon model, not the limiting graph in Figure 3
or the flow of any particular perturbation. No numerical step enters a proof.
"""
from mpmath import mp


def require(test, what):
    if not test:
        raise ArithmeticError(what)


def sample(precision):
    with mp.workdps(precision):
        m = mp.exp(-40*mp.pi)
        eps = (m/2)**(mp.mpf(2)/5)
        scale = eps**2*mp.sqrt(eps)
        kappa = eps**2/2-101*scale/100
        poles = (-mp.one, eps, 3*eps/2)
        residues = [a/mp.fprod(a-b for b in poles if b != a) for a in poles]

        def polynomial(x):
            return mp.fprod(x-a for a in poles)

        # At a zero of Q_epsilon the incoming height must have this u.
        # The left side of (6.2) increases strictly in u, so the action
        # difference at this candidate has the sign of Q_epsilon(r).
        def candidate(r):
            u = mp.sqrt(2*kappa+m*r*r)
            require(0 < u < eps, "incoming point outside (0, epsilon)")
            return u

        def action(r):
            u = candidate(r)
            return mp.fsum(w*mp.log(abs((a-u)/(a+r)))
                           for a, w in zip(poles, residues))

        ends = list(map(mp.mpf, ("0.05", "0.5", "0.98", "0.999")))
        signs = [mp.sign(action(r)) for r in ends]
        require(signs == [1, -1, 1, -1], "endpoint signs")
        results = []
        tol = mp.power(10, 30-precision)
        for left, right, direction in zip(ends, ends[1:], signs):
            for _ in range(4*precision):
                if right-left <= tol:
                    break
                mid = (left+right)/2
                if direction*action(mid) > 0:
                    left = mid
                else:
                    right = mid
            r = (left+right)/2
            require(right-left <= tol and abs(action(r)) < 10**6*tol,
                    "bisection width or action residual")
            ratio = polynomial(candidate(r))/polynomial(-r)
            slope = r*(m-ratio)/scale
            multiplier = m/ratio
            require(direction*slope < 0 and multiplier > 0, "slope or multiplier")
            results.append((r, slope, multiplier))
        return results


def fixed(value, places):
    """Round to a fixed number of decimals without converting to binary64."""
    integer, fraction = divmod(int(mp.nint(abs(value)*10**places)), 10**places)
    return ("-" if value < 0 else "") + f"{integer}.{fraction:0{places}d}"


if __name__ == "__main__":
    first, second = sample(85), sample(130)
    with mp.workdps(130):
        require(all(abs(a-b) < mp.mpf("1e-40")
                    for row, other in zip(first, second) for a, b in zip(row, other)),
                "precision comparison")
        print("Fixed-epsilon model, c = 1.01, at 85 and 130 decimal digits")
        print("r                  Q_epsilon'(r)   multiplier")
        for r, slope, multiplier in second:
            print(f"{fixed(r, 15)}  {fixed(slope, 8):>11}    {fixed(multiplier, 8)}")
