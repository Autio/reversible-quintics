"""Reproduce the finite checks in mirrors.pdf with exact coefficients."""
from sympy import I, cos, expand, integrate, pi, sin, symbols

x, y, theta, mu = symbols("x y theta mu", real=True)
z = x + I*y


def terms(m, weight):
    return [(i, j) for j in range(weight // m + 1)
            for i in range((weight - m*j) // 2 + 1)]


def dimension(m, d):
    # A reversible field in complex coordinates has purely imaginary
    # coefficients and monomials z^i zbar^j with i-j = 1 mod m.
    return sum((i-j-1) % m == 0 for i in range(d+1) for j in range(d+1-i))


def check_lift(m):
    # Columns corresponding to the two quotient velocities (1,0) and (0,1).
    s, t, v = x*x + y*y, expand(z**m).as_real_imag()[0], expand(z**m).as_real_imag()[1]
    columns = [I*(x-I*y)**(m-1)/2, -I*z/m]
    for j, field in enumerate(columns):
        f, g = expand(field).as_real_imag()
        for i, u in enumerate((s, t)):
            assert expand(f*u.diff(x) + g*u.diff(y) - (v if i == j else 0)) == 0
    assert expand(s.diff(x)*t.diff(y)-s.diff(y)*t.diff(x) + 2*m*v) == 0
    # x'=y, y'=-x+x²+(mu+x)y after x=s-1, y=t in the quotient.
    a = s-1
    example = expand(columns[0]*t + columns[1]*(-a+a*a+(mu+a)*t))
    deg = example.as_poly(x, y).total_degree()
    assert deg == max(2*m-1, m+3)
    return deg


for m in range(2, 41):
    for d in range(4*m+1):
        assert dimension(m, d) == len(terms(m, d+1-m)) + len(terms(m, d-1))
    first = max(2*m-1, m+3)
    if m >= 3:
        p = terms(m, m)
        q = terms(m, 2*m-2)
        assert set(p) == {(i, 0) for i in range(m//2+1)} | {(0, 1)}
        assert set(q) == ({(i, 0) for i in range(m)}
                          | {(i, 1) for i in range((m-2)//2+1)})
    for d in range(first):
        if (0, 1) in terms(m, d+1-m):
            assert all(i+j <= 1 for i,j in terms(m, d+1-m))
            assert all(j == 0 or (i,j) == (0,1) for i,j in terms(m,d-1))
    if m <= 10:
        print(f"m={m:2d}   example degree {check_lift(m):2d}   sectors {2*m:2d}")

for m,d in ((3,6), (4,7)):
    p,q = terms(m,d+1-m),terms(m,d-1)
    assert all(j == 0 and i <= 2 or (i,j) == (0,1) for i,j in p)
    assert all(j == 0 and i <= 3 or j == 1 and i <= 1 for i,j in q)

c, s = cos(theta), sin(theta)
a = -c*c*s + c*s*s
b = -c**3 + c*c*s
assert integrate(a, (theta, 0, 2*pi)) == 0
assert integrate(-a*b, (theta, 0, 2*pi)) == pi/4
assert integrate(s*s, (theta, 0, 2*pi)) == pi
print("Return displacement: pi*mu*r + (pi/4)*r^3 to leading orders.")
print("Dimensions agree through m=40, 0 <= d <= 4m. No orbit simulation.")
