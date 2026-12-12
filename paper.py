from io import BytesIO
from pathlib import Path
import matplotlib
from matplotlib import mathtext
from matplotlib.font_manager import FontProperties
from reportlab.pdfgen import canvas
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.utils import ImageReader
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
matplotlib.rcParams['mathtext.fontset']='stix'
for name,file in [('Body','STIXGeneral'),('Bold','STIXGeneralBol'),('It','STIXGeneralItalic'),('BI','STIXGeneralBolIta'),('Sans','DejaVuSans'),('Heavy','DejaVuSans-Bold')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(matplotlib.get_data_path())/'fonts/ttf'/(file+'.ttf'))))
pdfmetrics.registerFontFamily('Body',normal='Body',bold='Bold',italic='It',boldItalic='BI')
title='Exact precision for origin recovery on a finite dyadic grid'
c=canvas.Canvas('dyadic-grid.pdf',pagesize=(595,842),invariant=1)
c.setTitle(title)
c.setAuthor('Karan Javaji')
c.setSubject('Level-dependent 2-adic precision, interpolation and a finite-size correction')
ink='#12263B'; teal='#006A68'; grey='#435a6d'; pale='#C0D3D5'
x=53; w=489
def txt(X,Y,s,f='Sans',sz=9,col=ink,right=False):
    c.setFillColor(colors.HexColor(col));c.setFont(f,sz)
    (c.drawRightString if right else c.drawString)(X,Y,s)
def line(y):
    c.setStrokeColor(colors.HexColor(pale));c.setLineWidth(.6);c.line(x,y,x+w,y)
def page(k,tag):
    global y,pg
    pg=k; y=770
    txt(x,802,'KARAN JAVAJI', 'Heavy',8,teal)
    txt(542,802,tag.upper(),'Sans',8,grey,True);line(790);line(53)
    txt(x,35,'PREPRINT     /     12 DECEMBER 2026     /     V1.0','Sans',8,grey)
    txt(542,35,f'{k}   /   5','Heavy',8,teal,True)
def end():
    print(pg,round(y,2))
    c.showPage()
def heading(s):
    global y
    y-=22;txt(x,y,s,'Bold',22);y-=15
def sub(s):
    global y
    y-=15;txt(x,y,s,'Heavy',10.3,teal);y-=8
def gap(size=5):
    global y
    y-=size
def par(s,size=11.95,lead=15.3,space=7,col=ink):
    global y
    s=s.replace('<super>', '<super rise="4" size="8.5">').replace('<sub>', '<sub rise="2.6" size="8.5">')
    p=Paragraph(s,ParagraphStyle('p',fontName='Body',fontSize=size,leading=lead,textColor=colors.HexColor(col),splitLongWords=False))
    h=p.wrap(w,2000)[1];y-=h;p.drawOn(c,x,y);y-=space
def eq(s,sz=14.5):
    global y
    b=BytesIO();mathtext.math_to_image('$'+s+'$',b,format='png',dpi=420,prop=FontProperties(size=sz),color=ink)
    im=ImageReader(b);W,H=im.getSize();k=min(72/420,(w-2)/W)
    y-=H*k+2;c.drawImage(im,x+(w-W*k)/2,y,width=W*k,height=H*k,mask='auto');y-=10
def ref(t,url):
    return f'<link href="{url}" color="{teal}"><u>{t}</u></link>'
page(1,'2-adic interpolation')
txt(x,741,'Exact precision for origin recovery','Bold',27)
txt(x,710,'on a finite dyadic grid','Bold',27)
y=692
par('<b>Karan Javaji</b>   ·   Independent researcher   ·   '+ref('ORCID 0009-0007-0694-5602','https://orcid.org/0009-0007-0694-5602'),11.5,15,13,grey)
par('<b>Abstract.</b> How many bits of a polynomial on a collection of 2-adic balls determine its value at zero? For requests constant on each valuation level we give a descending recurrence for the least degree of an invisible difference. It operates directly on the level description. The same counts give a matching interpolation certificate. For the scaling motivated by tensor contraction we compute the first finite correction to the optimal normalized precision, uniformly in the degree multiplier. The proof separates classical factorial valuations from the cost of extrapolating to a prescribed point.')
sub('1   The information available')
par('Write <i>v</i> for the additive 2-adic valuation with <i>v</i>(2) = 1 and <i>v</i>(0) = ∞. Fix integers <i>a</i> ≥ <i>u</i> ≥ 1, <i>p</i> ≥ 1 and <i>d</i> ≥ 0. Put <i>L</i> = 2<super>a</super>, α = 2<i>L</i> and <i>S</i> = {−<i>L</i>, …, <i>L</i> − 1}. Let <i>F</i> have degree at most <i>d</i> over the 2-adics or a finite unramified extension. Require every polynomial <i>F</i>(<i>t</i> + α<i>Z</i>), <i>t</i> ∈ <i>S</i>, to have integral coefficients.')
par('For each <i>i</i> = 0, …, <i>u</i> − 1 we receive every coefficient to <i>P</i><sub>i</sub> bits at every center with <i>v</i>(<i>t</i>) = <i>i</i>. There are <i>D</i><sub>i</sub> = 2<super>a−i</super> such centers. Each precision is a nonnegative integer. All other balls have precision zero. The goal is <i>F</i>(0) modulo 2<super>p</super>. Call a difference invisible if its data vanish and its target does not.')
sub('Theorem 1   Exact threshold')
par('Process <i>i</i> from <i>u</i> − 1 down to zero. Compute the following nonnegative counts.')
eq(r'G_i(n)=\sum_{k=0}^{a-i}\left\lfloor n/2^k\right\rfloor,\qquad X_i=\sum_{j=i+1}^{u-1}(j-i)n_j,')
eq(r'n_i=\min\{n\in\mathbb{Z}_{\geq 0}:G_i(n)\geq P_i-p+1+X_i\},\qquad N=\sum_{i=0}^{u-1} n_i.')
par('The least degree of an invisible difference is <i>N</i>. Thus the data suffice exactly when <i>d</i> &lt; <i>N</i>. In that case <i>d</i> + 1 scalar evaluations in a suitable unramified extension suffice in total at the specified precisions.')
sub('Theorem 2   Finite correction')
par('Take <i>a</i> = 2<i>u</i> and <i>d</i> = <i>M</i>(2<i>L</i> − 1) with integral <i>M</i> ≥ 1. Minimize the maximum of <i>u</i>(<i>P</i><sub>i</sub> − <i>p</i>)/(<i>M D</i><sub>i</sub>) over successful schedules. The optimum <i>C</i> obeys the following bounds for every <i>u</i> and <i>M</i>. Section 3 gives a tighter finite interval.')
eq(r'6-\frac{4}{u}-\frac{66}{u^2}\ \leq\ C\ \leq\ 6-\frac{4}{u}+\frac{7}{u^2}.',16)
end()
page(2,'Exact threshold')
heading('2   Matching certificates')
par('The cost <i>X</i><sub>i</sub> comes from normalizing each factor at zero. Roots closer to zero create denominators on the current level. Roots farther away create no such loss. This asymmetry permits a single descending pass.')
sub('An invisible polynomial of degree N')
par('At level <i>i</i> take the first <i>n</i><sub>i</sub> odd multiples of 2<super>i</super>, reduced modulo α into <i>S</i>, in order with repetition. Let <i>q</i> range over the resulting multiset. Consider')
eq(r'H(T)=2^{p-1}\prod_q(1-T/q).',16)
par('Its origin valuation is <i>p</i> − 1. The minimum coefficient valuation of a product adds, since after removing the content of each factor the reductions have nonzero product. At a center <i>t</i> of valuation <i>i</i>, the contribution of a root <i>q</i> of valuation <i>j</i> to the content valuation of <i>H</i>(<i>t</i> + α<i>Z</i>) is')
eq(r'\min\{v(t-q),a+1\}-j.')
par('This is zero for <i>j</i> &lt; <i>i</i> and <i>i</i> − <i>j</i> for <i>j</i> &gt; <i>i</i>. When <i>j</i> = <i>i</i>, count a unit for every <i>k</i> from 0 to <i>a</i> − <i>i</i> such that <i>q</i> and <i>t</i> coincide modulo 2<super>i+1+k</super>. The cyclic ordering gives at least ⌊<i>n</i><sub>i</sub>/2<super>k</super>⌋ matches for each <i>k</i>. Thus the content valuation is at least <i>p</i> − 1 + <i>G</i><sub>i</sub>(<i>n</i><sub>i</sub>) − <i>X</i><sub>i</sub> ≥ <i>P</i><sub>i</sub>. At all centers of valuation at least <i>u</i> every factor contributes zero. This proves integrality and invisibility, including when some levels request zero bits.')
sub('Interpolation when d is smaller')
par('Take the first <i>d</i> + 1 entries, taking deeper levels first and a prefix of the final level. Lift each entry <i>t</i> to <i>x</i> = <i>t</i> + αζ. Use distinct residues for ζ within each center. An unramified extension with at least <i>d</i> + 2 residue elements suffices. Each evaluation is known to the precision of its center. Distinct lifted points have difference valuation exactly min{<i>v</i>(<i>t</i> − <i>q</i>), <i>a</i> + 1}.')
par('The Lagrange weight at zero of a selected <i>x</i> is the product of (−<i>y</i>)/(<i>x</i> − <i>y</i>) over the other points. Deeper levels contribute <i>X</i><sub>i</sub> to its valuation and shallower ones zero. At the same level at most ⌊(<i>n</i><sub>i</sub> − 1)/2<super>k</super>⌋ other entries match each congruence, even for a prefix. Minimality at this occupied level gives')
eq(r'P_i+v(\ell_x(0))\ \geq\ P_i+X_i-G_i(n_i-1)\ \geq\ p.')
par('Thus any representatives give the same answer modulo 2<super>p</super>. Compute in the fraction field before reducing the integral sum. Negative weight valuations require exact arithmetic or guard digits. This proves Theorem 1. On a deterministic adaptive transcript, adding the invisible polynomial leaves every observed reply unchanged, so the same necessity test applies to the final precisions.')
sub('Cost of deciding the threshold')
par('For <i>n</i> = <i>D</i><sub>i</sub><i>q</i> + <i>r</i>, 0 ≤ <i>r</i> &lt; <i>D</i><sub>i</sub>, summing binary digits gives <i>G</i><sub>i</sub>(<i>n</i>) = 2<i>n</i> − <i>q</i> − popcount(<i>r</i>). Its difference from (2 − 1/<i>D</i><sub>i</sub>)<i>n</i> is at most <i>a</i> − <i>i</i>. Binary search therefore needs a window of width at most <i>a</i> − <i>i</i> + 1 around the linear estimate. Update the running total and add the new total to <i>X</i> for the next level. Since <i>G</i><sub>i</sub>(<i>n</i>) ≥ <i>n</i>, these states grow by at most a constant factor per step after adding the largest request plus one. The test is polynomial in <i>a</i>, <i>u</i> and the bit lengths of the inputs. Expanding the certificates can take much longer.')
end()
page(3,'Finite-size analysis')
heading('3   Optimizing the worst request')
par('A constant difference of 2<super>p−1</super> rules out a negative optimum. For a nonnegative price <i>c</i>, supply every level with <i>P</i><sub>i</sub> = <i>p</i> + ⌊<i>cD</i><sub>i</sub>⌋ bits. This dominates any schedule at normalized cost ≤ <i>uc</i>/<i>M</i>, even with individual center requests on the same levels. The minimum successful price <i>c</i><sub>∗</sub> exists. All changes occur at multiples of 1/<i>L</i>, and at <i>cL</i> = 2<i>d</i> level zero alone suffices. Thus binary search gives the exact optimum <i>C</i> = <i>uc</i><sub>∗</sub>/<i>M</i>. The recurrence cancels <i>p</i>.')
sub('The continuous calculation')
par('Replace <i>G</i><sub>i</sub>(<i>n</i>) by 2<i>n</i> and the extra request by <i>cD</i><sub>i</sub>. After <i>k</i> levels, divide the running total and the next cross term by the next width <i>D</i> = 2<super>u+1+k</super> to obtain <i>x</i> and <i>y</i>. Start at (0, 0). The next ideal count is <i>zD</i>, where')
eq(r'z=(c+y)/2,\qquad (x,y)\longmapsto ((x+z)/2,\ (y+x+z)/2).')
par('Substitution gives (<i>x</i>, <i>y</i>) = <i>c</i>(<i>A</i><sub>k</sub>, <i>B</i><sub>k</sub>) at every step, with')
eq(r'A_k=\frac{k}{6}+\frac{1-4^{-k}}{9},\qquad B_k=\frac{k}{3}-\frac{1-4^{-k}}{9},\qquad c_0=\frac{d}{2L A_u}.')
par('The final width is 2<i>L</i>, so at <i>c</i><sub>0</sub> the ideal counts sum to exactly <i>d</i>. We claim')
eq(r'c_0-\frac{2M+2u+2}{2^{u+1}}<c_*\leq c_0.',16)
sub('Two directions of rounding')
par('At price <i>c</i><sub>0</sub>, each integer count strictly exceeds its ideal counterpart by descending induction. Indeed <i>G</i><sub>i</sub>(<i>n</i>) ≤ 2<i>n</i>, the integer cross term is at least the ideal one and ⌊<i>c</i><sub>0</sub><i>D</i><sub>i</sub>⌋ + 1 &gt; <i>c</i><sub>0</sub><i>D</i><sub>i</sub>. Thus <i>N</i> &gt; <i>d</i>.')
par('Conversely round each ideal count at <i>c</i><sub>0</sub> down to <i>m</i><sub>i</sub>. Their sum is at most <i>d</i>. Rounding down loses at most two in twice the count and can only decrease the cross term. Also <i>z</i> ≤ 2<i>c</i><sub>0</sub><i>A</i><sub>k+1</sub> ≤ 2<i>c</i><sub>0</sub><i>A</i><sub>u</sub> &lt; 2<i>M</i>. By the digit identity the further loss 2<i>m</i><sub>i</sub> − <i>G</i><sub>i</sub>(<i>m</i><sub>i</sub>) is at most 2<i>M</i> + 2<i>u</i>. Since <i>D</i><sub>i</sub> ≥ 2<super>u+1</super>, at any nonnegative price at or below the left endpoint the resulting integer excess is at least ⌊<i>cD</i><sub>i</sub>⌋ + 1. Here the bound before taking integers is strict because the rounding loss is strictly less than two. The product in Section 2 then witnesses failure.')
sub('Uniform error')
par('Put <i>q</i> = 4<super>−u</super>, <i>U</i> = <i>uc</i><sub>0</sub>/<i>M</i>. Then <i>UA</i><sub>u</sub> = <i>u</i>(1 − <i>q</i>/2), giving')
eq(r'u^2(U-6+4/u)A_u=4u(1-q)/9+2u^2q/3-u^3q/2.')
par('Use <i>A</i><sub>u</sub> ≥ <i>u</i>/6 and <i>u</i>²<i>q</i> ≤ 1 to bound the scaled error between −3 and 7. Further, <i>u</i>²(<i>U</i> − <i>C</i>) ≤ 3<i>u</i><super>4</super>/2<super>u</super> ≤ 63, using 2<i>M</i> + 2<i>u</i> + 2 ≤ 6<i>uM</i>. Check <i>u</i><super>4</super> ≤ 21 · 2<super>u</super> through 6 and then use (7/6)<super>4</super> &lt; 2. This proves Theorem 2.')
sub('Asymptotic consequence')
par('The tighter bracket bounds the rounding error by a constant times <i>u</i>²/2<super>u</super>, uniformly for <i>M</i> ≥ 1. Expanding <i>U</i> gives <i>C</i> = 6 − 4/<i>u</i> + 8/(3<i>u</i>²) + O(<i>u</i><super>−3</super>). This last expansion is a written corollary of the finite bracket.')
end()
page(4,'Comparison and application')
heading('4   What the specialization adds')
par('Johnson [1, Propositions 2.2, 3.1 and 3.8] gives the truncated floor sum starting at <i>k</i> = 1 and a shuffle rule for residue classes. The <i>k</i> = 0 term here is the common first bit on a level. Higher orderings [2] and tree factorials [3] provide the general setting. Our calculation keeps the signed cross term from the target zero and inverts the local sums in descending order. This avoids forming a list of length <i>d</i> + 1 or enumerating the centers to decide feasibility.')
sub('An alternative via weighted greedy selection')
par('The distinction from the general theory is small enough to make explicit. Allow separate precisions <i>P</i><sub>t</sub> on all balls including zero. Put <i>e</i>(<i>x</i>, <i>y</i>) = min{<i>v</i>(<i>x</i> − <i>y</i>), <i>a</i> + 1} and <i>r</i>(<i>x</i>) = <i>e</i>(<i>x</i>, 0). Greedily choose <i>d</i> + 1 centers with repetition, each time maximizing the precision minus the sum of <i>e</i> against earlier choices. Grinberg and Petrov [4, Theorem 8.6], with ultrametric distances −<i>e</i>, imply that this list maximizes the total precision less the sum of <i>e</i> over all unordered index pairs.')
eq(r'R=\min_j\left(P_{x_j}+\sum_{k\ne j}[r(x_k)-e(x_j,x_k)]\right).')
par('Lift as in Section 2, using nonzero residues at zero. Lagrange interpolation gives at least <i>R</i> bits. Remove a minimizing index <i>j</i>. Replacing it by any <i>t</i> cannot improve the maximum, so')
eq(r'R+\sum_{k\ne j}[e(t,x_k)-r(x_k)]\ \geq\ P_t.')
par('At <i>t</i> = 0 this gives <i>R</i> ≥ 0. Use the remaining centers as roots, replacing zero by α, and scale the product by 2<super>R</super>. It vanishes to all requested precisions with origin valuation exactly <i>R</i>. Thus the generic selection result already leads to an exact dense algorithm and sparse sampling. The direct implementation uses O((<i>d</i> + 1)α) score updates. The level recurrence compresses the test, and Section 3 analyzes its optimum.')
sub('A concrete use in a polynomial deformation')
par('For <i>u</i> = 2, <i>M</i> = 64, <i>p</i> = 1 we have <i>d</i> = 1,984. Requests (2,152, 1,076) give <i>N</i> = 1,983. Raising each by one gives <i>N</i> = 1,985 and the optimal normalized score 269/64. One certificate has 1,408 and 575 roots. The other uses 1,409 and 576 scalar samples.')
par('In the reference contraction [5], a local step reconstructs a degree-bound-<i>d</i> polynomial at each active center with <i>d</i> + 1 evaluations per center. If only the origin is needed, the certificate instead specifies <i>d</i> + 1 across all centers. The accompanying example evaluates the four-wire deformation directly for two one-variable formulas. It computes the residues first and then interpolates. The direct truth counts are 1 for two copies of the positive clause and 0 when the second clause is negative.')
for i,arr in enumerate([('Degree bound','Active centers','Reference slots','Selected slots','Recovered counts'),('28','4','116','29','1, 0'),('124','24','3,000','125','1, 0')]):
    y-=16
    for pos,label in zip((0,93,194,294,386),arr):
        txt(x+pos,y,label,'Heavy' if not i else 'Sans',8.4 if not i else 9.4,teal if not i else ink)
    line(y-4)
gap(10)
par('These are evaluation counts for one interpolation step. They exclude field arithmetic, batching and recursive cost. They do not establish a runtime improvement for SAT.',11.6,14,4,grey)
end()
page(5,'Scope and sources')
heading('5   Precedents and proof scope')
sub('Why the leading constant is excluded from the claim')
par('The October witness [6, equations 1–3] gives a tapered product. In that notation take taper length <i>b</i> = <i>u</i> + ⌈log<sub>2</sub>(<i>u</i> + 1)⌉ ≤ 2<i>u</i>, multiplicity unit <i>h</i> = ⌊<i>M</i>/<i>b</i>⌋ and retain only requests with <i>i</i> &lt; <i>u</i>. For <i>m</i> = <i>b</i> − <i>i</i>, summing the full geometric tail gives the following content per unit of multiplicity.')
eq(r'm(a+1-i)+D_i\sum_{j=1}^{a-i}\frac{j\min(j,m)}{2^j}=D_i\left(6-\frac{2m+6}{2^m}\right)-m.')
par('The least <i>m</i> grows without bound. If <i>M</i>/<i>u</i> grows too, <i>uh</i>/<i>M</i> tends to 1. Together with the sufficient schedule in [7, Lemmas 2.3–2.4], this already gives the limiting 6 in that regime. Our finite interval also applies for fixed <i>M</i>. Related two-node work [8] studies a different jet model. The contribution proposed here is the compressed target-specific calculation and its finite analysis. No claim of exhaustive priority is made.')
sub('What has been checked')
par('Lean 4.35.0 and con-ron checked the count threshold, interpolation and obstruction for an abstract valued field with the specified ratios, the optimal price, its error bounds and the existence of a sample set. The point construction and transfer to coefficient data are written arguments. In the union of finite unramified extensions choose integral ζ with pairwise distinct residues, indexed by nonnegative integers. For <i>h</i> = <i>a</i> − <i>i</i> and point index (<i>h</i>, <i>j</i>) use')
eq(r'x_{h,j}=2^{a-h}(2(j\,\mathrm{mod}\,2^h)+1)+2^{a+1}\zeta_{\lfloor j/2^h\rfloor}.')
par('For distinct indices the valuation of (<i>x</i> − <i>y</i>)/(−<i>y</i>) is the number of matching binary prefixes from the low end, through length <i>h</i>, including zero, on equal levels. On unequal levels it is min{0, <i>h</i><sub>y</sub> − <i>h</i><sub>x</sub>}. Powers of two supply every integer valuation. Only finitely many points are needed for recovery. Section 2 constructs the failure polynomial over the base field. The dense comparison, software and cost analysis are outside Lean.')
par('The model allows every polynomial satisfying the degree and integrality hypotheses. Its obstruction need not be realized by two Boolean formulas. This gives no SAT complexity bound. AI tools assisted the research, proof development, implementation and writing. This preprint has not been peer reviewed.',11.4,14,5,grey)
sub('References   /   linked primary sources')
refs=[
('K. Johnson. Computing r-removed P-orderings and P-orderings of order h (2010).','https://www.numdam.org/item/10.5802/acirm.31.pdf#page=5'),
('M. Bhargava. On P-orderings, rings of integer-valued polynomials, and ultrametric analysis (2009).','https://doi.org/10.1090/S0894-0347-09-00638-9'),
('O. Amini. Logarithmic tree factorials (2016).','https://arxiv.org/abs/1611.02142'),
('D. Grinberg and F. Petrov. A greedoid and a matroid inspired by Bhargava’s p-orderings.','https://arxiv.org/pdf/1909.01965#page=29'),
('OpenAI. The Exponential Time Hypothesis is False. Contraction source, lines 163–190 and 317–325.','https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex#L317-L325'),
('1337isnot1337. A witness for the tapered Hermite precision scale. Revision bbe78b3 (2026).','https://github.com/1337isnot1337/integer-factoring/blob/bbe78b3e2870024ff9a8c3074432a55c1a000c25/research/tapered-hermite-precision-witness.md'),
('B. Vandebroek. Explicit constants for subexponential #k-SAT. Section 2 (2026).','https://www.alphaxiv.org/abs/2611.subexponential-sat-tensor-contraction.pdf#page=4'),
('AMRAL. R13, Hermite origin recovery for implicit child tensors (2026).','https://amral.evemisslab.com/en/research-packages/pnp-lit/PNP_LIT_R13_Hermite_Implicit_Closure_20261117/')]
for i,(t,url) in enumerate(refs,1):
    par(f'[{i}]  '+ref(t,url),10.4,12.6,2.5)
gap(6)
par('© 2026 Karan Javaji. Note under '+ref('CC BY 4.0','https://creativecommons.org/licenses/by/4.0/')+'. Original code under MIT. Thanks to '+ref('Sulmone’s INT-H comparison','https://github.com/sulmone/ai-research/blob/main/ecdlp-barriers/NOVELTY.md')+' for the pointer to [6].',10.2,12,0,grey)
end()
c.save()
