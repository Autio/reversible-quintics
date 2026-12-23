"""Generate mirrors.pdf with ReportLab. Run in the repository root."""
from math import cos, sin, pi
from pathlib import Path
import os
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle

fonts = Path(os.environ.get("MIRROR_FONTS", "/System/Library/Fonts/Supplemental"))
for f, n in [('Book','Georgia'),('Head','Georgia Bold'),('It','Georgia Italic'),
             ('Label','Arial'),('Bold','Arial Bold'),('Math','Arial Unicode')]:
    fm.registerFont(TTFont(f, str(fonts / (n+'.ttf'))))
fm.registerFontFamily('Book', normal='Book', bold='Head', italic='It')
C = Canvas("mirrors.pdf", pagesize=(595,842), invariant=True)
C.setTitle("How many reversing lines can a polynomial field have and still carry a limit cycle?")
C.setAuthor("Petri Mikael Autio · AI Science Experiments")
C.setCreator("AI Science Experiments")
ink='#162f42'
teal='#00695f'
red='#a34426'
gray='#485f70'
repo="https://github.com/Autio/reversible-quintics"
def label(x,y,t,f="Label",sz=9,col=gray,right=False):
    C.setFont(f,sz)
    C.setFillColor(colors.HexColor(col))
    (C.drawRightString if right else C.drawString)(x,y,t)
def rule(y):
    C.setLineWidth(0.55)
    C.setStrokeColor(colors.HexColor('#b1c6cd'))
    C.line(52,y,543,y)
def page(i,section):
    global y
    label(52,801,"PLANAR DYNAMICS     /     RESEARCH DRAFT","Bold",9,teal)
    label(543,801,section.upper(),"Label",9,gray,True)
    rule(786)
    rule(52)
    label(52,33,"23 DEC 2026     /     AUTIO     /     REVERSIBLE QUINTICS","Label",8.5,gray)
    label(543,33,f"{i}   /   4","Bold",9,teal,True)
    y=759
def end():
    print('Remaining space',round(y-52))
    assert y>=51
    C.showPage()
def title(t):
    global y
    size=min(20,490*20/fm.stringWidth(t,'Head',20))
    label(52,y,t,'Head',size,ink)
    y-=31
def body(s,f='Book',sz=10.9,lead=15.3,gap=9,col=ink,x=52,width=491):
    global y
    style=ParagraphStyle('text',fontName=f,fontSize=sz,leading=lead,textColor=colors.HexColor(col))
    p=Paragraph(s,style)
    w,h=p.wrap(width,770)
    y-=h
    p.drawOn(C,x,y)
    y-=gap
def math(s,sz=13):
    body(s,'Math',sz,17.4,8,teal,x=65,width=475)
def subtitle(s):
    global y
    y-=13
    label(52,y,s,'Bold',12,teal)
    y-=9
def note(s):
    body(s,'Label',9.8,13.3,7,gray)
def cite(url,title):
    return f'<a color="{teal}" href="{url}">{title}</a>'

def sectors(x,y,m):
    C.saveState()
    C.translate(x,y)
    R=60
    C.setStrokeColor(colors.HexColor('#8ba7ae'))
    C.setLineWidth(.8)
    for k in range(m):
        a=k*pi/m
        C.line(-R*cos(a),-R*sin(a),R*cos(a),R*sin(a))
    for k in range(2*m):
        C.saveState()
        C.rotate((k+.5)*180/m)
        C.translate(36,0)
        C.setLineWidth(1.7)
        C.setStrokeColor(colors.HexColor([teal,red][k%2]))
        C.ellipse(-10,-7,10,7)
        C.restoreState()
    C.restoreState()

page(1,"The question")
title("How many reversing lines can a polynomial field")
y+=8
title("have and still carry a limit cycle?")
body("Petri Mikael Autio    ·    AI Science Experiments    ·    23 December 2026", "Label",10,14,13,gray)
body("Draw three lines through the origin, sixty degrees apart. Can a polynomial vector field have an isolated closed orbit if reflection in each line reverses time? A quintic cannot. A sextic can, and if it has one such orbit it has exactly six.")
body("Take a real polynomial field F on the plane. A reversing line is the fixed line of a Euclidean reflection R satisfying F(Rz) = −DR F(z). Count each isolated nonconstant periodic image once. Degree means total degree, taking the larger of the two components.")
subtitle("Theorem 1. The first possible degree")
body("Prescribe m equally spaced reversing lines through one point, m ≥ 2. Further reversing lines are allowed. The least degree for a limit cycle is")
math("d<sub>min</sub>(m) = max {2m − 1, m + 3}.",15)
for j,m in enumerate((2,3,4)):
    x=136+161*j
    sectors(x,y-67,m)
    label(x-54,y-144,f"{m} lines    /    degree {max(2*m-1,m+3)}","Bold",10,teal)
y-=162
note("One small cycle per sector in the construction on page 3. The colours mark opposite signs of the time factor. These sketches show the symmetry only.")
subtitle("Theorem 2. What happens at degrees six and seven")
body("With three prescribed lines at degree at most six, the possible counts are 0 and 6. With four prescribed lines at degree at most seven, they are 0 and 8. In particular any field of <i>exact</i> degree six with at least two distinct reversing lines and a limit cycle has precisely three such lines and six cycles.")
body("The argument uses the classical uniqueness theorem for cubic Liénard equations with linear damping. It does not need the recent quadratic bound. Page 4 explains what that bound adds when perpendicular axes are allowed and the degree ceiling is six.")
note("AI-assisted draft awaiting independent review. The general theorems here are written proofs. The last page lists the identities checked separately in Lean and the sources used.")
end()

page(2,"The quotient")
title("One equation for all the sectors")
body("Identify the plane with the complex numbers. Put the common point at zero and one mirror on the real axis. Write")
math("s = |z|²,      t = Re(z<super>m</super>),      v = Im(z<super>m</super>),      W = {(s,t) : s &gt; 0, t² &lt; s<super>m</super>}.")
body("Give s weight 2 and t weight m. Let B(m,d) be the supremum of cycle counts in the whole (s,t)-plane for s′ = P(s,t), t′ = Q(s,t), with the indicated weighted degree bounds")
math("wt P ≤ d + 1 − m,                       wt Q ≤ d − 1.")
body("A negative ceiling permits only zero. Let H(m,d) be the supremum for the m prescribed reversing lines at degree at most d. We allow infinity in both definitions.")
subtitle("Proposition.  H(m,d) = 2m B(m,d)")
body("<b>Factorization.</b> The derivatives of s and t along F change sign under reflection. Each therefore vanishes on all m lines and is divisible by the product of their linear forms, a nonzero constant times v. The two quotients are invariant polynomials.")
body("To see the degree bounds, expand in z and its conjugate. Rotation through 2π/m forces the exponent difference to be a multiple of m. After removing powers of s, reflection pairs the remaining powers into real parts of powers of z<super>m</super>. These satisfy the recurrence U<sub>j+2</sub> = 2t U<sub>j+1</sub> − s<super>m</super> U<sub>j</sub>, with U<sub>0</sub> = 1 and U<sub>1</sub> = t. This preserves weight. Before division the degree bounds were d+1 and d+m−1.")
body("<b>Conversely,</b> take any such P and Q. In complex notation set")
math("F(z) = i [ conj(z<super>m−1</super>) P(s,t)/2 − z Q(s,t)/m ].")
body("Both terms have degree at most d. For w<super>m</super> = 1, substituting w·conj(z) gives −w·conj(F(z)). Direct differentiation gives (ds/dτ, dt/dτ) = v(P,Q), with τ the original time. The Jacobian of (s,t) is −2mv. Polar coordinates give a diffeomorphism from each open sector onto W.")
body("<b>Counting.</b> An isolated orbit avoids each mirror by the crossing argument on page 3. In a sector the time factor has constant sign. Along a compact orbit its absolute value is bounded away from zero. The local return maps agree up to conjugacy and possible inversion, so exactly the quotient cycles lying wholly in W lift, once per sector.")
body("For the reverse inequality choose any finite collection of quotient cycles. Translate them far enough in the positive s direction to put them all in W. Replacing s by s minus that shift preserves both weight ceilings. Lifting now gives 2m copies of every chosen cycle. Taking suprema proves the claim without assuming a maximizing field exists.")
subtitle("At degree 2m − 1 the quotient is exactly a Liénard problem")
body("For m ≥ 3 write a = floor(m/2). The bounds give P = p(s)+bt and Q = q(s)+tR(s), with degrees of p, q and R at most a, m−1 and a−1. By page 4 this gives a Liénard equation with restoring degree ≤ m−1 and damping degree ≤ a−1. Every such equation occurs for p = 0, b = 1. Thus H(m,2m−1) is 2m times that Liénard supremum.")
end()

page(3,"Obstruction and construction")
title("Where the degree threshold comes from")
subtitle("Why an isolated orbit stays in a sector")
body("A nonstationary solution on a mirror crosses it transversely, since its velocity there is normal to the line. A closed orbit meeting the line must cross again. Start slightly farther along the line. Continuous dependence and transversality give a nearby second crossing. Reflecting the segment and reversing time closes it. Uniqueness joins the two pieces. The original curve has only finitely many transverse intersections with the line, so these give distinct periodic images.")
body("Here isolation can be tested on a short transverse segment. A periodic Jordan curve intersects such a segment at most once. Its intersections would have to alternate crossing direction, while the field points across the segment in one direction. Thus a nearby periodic orbit meeting a sufficiently short segment gives a fixed point of the local return map. Flow boxes around one circuit then give the neighbourhood definition of isolation, even for an orbit that might otherwise leave the sector.")
subtitle("Below the threshold")
body("If d &lt; 2m − 1, the first weight bound excludes t from P. Then s obeys a scalar autonomous equation and is constant on a periodic solution. The remaining scalar equation forces t to be constant too. For m = 2 at d ≤ 4 both components are affine. For m = 3 at d ≤ 5, P is affine and Q is a quadratic in s plus a constant multiple of t. In both exceptional cases the divergence is constant. Nonzero constant divergence excludes a closed orbit by Green’s theorem. At zero divergence a global Hamiltonian exists and a compact regular level curve has a collar of closed level curves, so none is isolated.")
subtitle("At the threshold")
body("Set x = s − 1 and y = t. The point (s,t) = (1,0) is inside W. In quotient time take")
math("x′ = y,                  y′ = −x + x² + (μ + x)y.")
body("The weights are m and at most m+2. The lift thus has degree at most max{2m−1, m+3}. Here is a return map calculation proving the existence of a small hyperbolic cycle. Set x = r cos θ and y = −r sin θ. Write c = cos θ and h = sin θ. At μ = 0 we obtain")
math("r′ = r² A,       θ′ = 1 + r B,       A = −c²h + ch²,       B = −c³ + c²h.")
body("In dr/dθ the first two terms are r²A − r³AB. Over a turn the quadratic term integrates to zero. Iterating that term contributes (<font name='Math'>∫</font>A)² = 0 at order three, and −<font name='Math'>∫</font>AB = π/4. The first variation in μ of the linear radial coefficient is h², with integral π. The return displacement divided by r therefore extends analytically with expansion")
math("πμ + (π/4) r² + O(μ² + |μ| r + r³).")
body("The implicit function theorem gives μ = −r²/4 + O(r³). At fixed μ the multiplier there is 1 + πr²/2 + O(r³). For small positive r this gives a hyperbolic cycle inside W, and the lift gives at least 2m cycles. The lower bound forces the degree to be exact.")
end()

page(4,"Sharp counts and sources")
title("Why the six cycles leave no room for a seventh")
body("For (m,d) = (3,6) the two weight ceilings are 4 and 5. For (4,7) they are 4 and 6. In both cases the quotient has the form")
math("s′ = p(s) + b t,                   t′ = q(s) + t R(s),")
body("where deg p ≤ 2, deg q ≤ 3 and deg R ≤ 1. In the first case deg q ≤ 2. If b = 0 the first equation is scalar. Otherwise y = p(s)+bt gives a global polynomial change of coordinates with")
math("s′ = y,             y′ = (p′ + R)y + bq − pR.")
body("This is a cubic Liénard equation with at most linear damping. The classical uniqueness result [1–4] gives at most one limit cycle. For constant damping use the divergence argument. A quadratic restoring force is covered by [1]. For an affine restoring force the extrema of s require its acceleration at y = 0 to have strictly negative slope. Translate and rescale to y′ = −s(1−ay)+cy, s′ = y. No cycle crosses 1−ay = 0, where y′ is constant. Dividing by 1−ay gives divergence c/(1−ay)² on the half-plane containing the cycle. This excludes isolation as on page 3. Page 3 gives attainment, and the zero field gives zero. This proves Theorem 2 for the prescribed lines.")
subtitle("What if only two lines are specified?")
body("Even products of reflections in reversing lines preserve the field. A nonzero translation symmetry forces a polynomial field to be independent of that coordinate, leaving a scalar autonomous equation in the other coordinate. This rules out periodic orbits and excludes parallel pairs. Two intersecting mirrors give a nonidentity rotation. Conjugating it by a mirror produces the inverse angle about the reflected centre. If the centre moved, composing with the original rotation would give a nonzero translation. Thus every mirror contains the centre.")
body("Infinitely many rotations would be dense, giving every mirror by continuity and contradicting axis avoidance. A finite rotation group of order m gives m equally spaced mirrors. For m ≥ 4, degree six is too low. For m = 2, central oddness rules out exact degree six. Thus a genuine sextic with a cycle must have m = 3.")
body("At degree <i>at most</i> six the two-line spectrum is {0, 4, 6, 8, 12, 16}. For perpendicular lines the weights are both 2 and the quotient is quadratic. Gerko’s bound [5] and the companion quintic examples give exactly the multiples of four. Three lines supply the missing six.")
subtitle("Sources and scope")
note("[1] W. A. Coppel, "+cite("https://doi.org/10.1007/978-3-322-96657-5_3","Some quadratic systems with at most one limit cycle")+" (1989).<br/>[2] F. Dumortier and C. Rousseau, "+cite("https://doi.org/10.1088/0951-7715/3/4/004","Cubic Liénard equations with linear damping")+" (1990).<br/>[3] F. Dumortier and C. Li, "+cite("https://doi.org/10.1088/0951-7715/9/6/006","On the uniqueness of limit cycles surrounding one or more singularities")+" (1996).<br/>[4] R. Huzak, "+cite("https://doi.org/10.1007/s12346-018-0302-3","Quartic Liénard equations with linear damping")+" (2019), introduction. See also Kooij and Zegeling, "+cite("https://doi.org/10.1216/rmjm/1022009285","Coexistence of centers and limit cycles")+" (2000), §3 for one mirror and §8 for two.<br/>[5] A. Gerko, "+cite("https://github.com/agerko1729/hilbert-16-quadratic","Four limit cycles for planar quadratic vector fields")+". "+cite(repo,"Companion project and code")+".<br/>For invariant theory see "+cite("https://doi.org/10.1016/j.jpaa.2008.08.002","Antoneli, Baptistelli, Dias and Manoel")+" (2009), J. Pure Appl. Algebra 213, 649–663.")
note("Petri Mikael Autio directed the project. OpenAI Codex developed the proofs and wrote the text. Lean checks the lift’s reversal and velocity identities and the Liénard substitution. Factorization, global counting for general m, uniqueness and the small-cycle argument are outside that check.")
end()
C.save()
