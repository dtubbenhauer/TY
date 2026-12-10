# 4. Local recoupling

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-4"></a>

## 4. Local recoupling

<!-- Source: source.tex line 2408; PDF page 17. -->


<a id="sec-classification"></a>


[Section 3C](../paper.md#sec-unitization) showed that, in multiplicity one, the red-red channels form a group ideal $A\subseteq S$. It also showed that once the recoupling data on $A\sqcup\{m\}$ are known, they extend to the ambient semigroup through 

```latex
\phi:S\longrightarrow A,\qquad \phi(s)=se=es,
```

 where $e$ is the identity of $A$.

We therefore first solve the local problem on $A\sqcup\{m\}$. This is essentially the original Tambara--Yamagami calculation [[TY98](../paper.md#bib-taya-fusion-rules)], now written in our diagrammatic language and over our ground field. To derive the constraints rather than assume them, we temporarily write the group as $G$, with identity $1$, and do not assume that $G$ is abelian. The pentagon will force $G$ to be abelian and determine the usual TY data $(\chi,\tau)$. We then return to the group ideal $A$ and extend these coefficients to the full semigroup through $\phi$.

For the usual TY calculus, the arbitrary-field local classification is already contained in [[Lip10](../paper.md#bib-li-generalized-ty), Example 4.6 and Corollary 4.10]; the coefficients below are in $k$. We rederive it in the diagrammatic conventions needed for the semigroup extension.


<a id="section-4a"></a>

### 4A. Vertex bases and matrix conventions

<!-- Source: source.tex line 2448; PDF page 17. -->


<a id="sec-gauge"></a>


Let $G$ be a finite group with $|G|>1$. Suppose that a finite semisimple $k$-linear monoidal category $\mathcal C$ has simple labels $\mathcal L_G=G\sqcup\{m\}$ and fusion rules in [Equation 1A.1](../paper.md#eq-fusion), with $G$ in place of $A$ and its identity as tensor unit.

<a id="ai-statement-048"></a>


**Remark 4A.1.** [Source](../source.tex#L2455); [PDF p. 17](../source.pdf#page=17).


We assume neither rigidity nor abelianity of $G$.

Choose one representative of each isomorphism class and take the unit maps to be identities. The associators are still to be determined; this categorical model is not assumed strict.

<a id="ai-statement-049"></a>


**Remark 4A.2.** [Source](../source.tex#L2464); [PDF p. 17](../source.pdf#page=17).


Before introducing the notation, it is useful to keep the two basic pictures in mind. In the strictification, the changes of tree are 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D093]}
 =\sum_f F^{rst;u}_{f,e}\,\text{[D094]},\quad
 \text{[D095]}
 =\sum_f (F^{rst;u})^{-1}_{e,f}\,\text{[D096]}.
\end{aligned}
\end{equation*}
```

 [D093](../diagram-index.md#d093); [D094](../diagram-index.md#d094); [D095](../diagram-index.md#d095); [D096](../diagram-index.md#d096)

 Thus reversing the trees interchanges fusion and splitting and inverts the change-of-basis matrix.

Changing a vertex basis is drawn as 

```latex
\begin{equation*}
(p_{rs}^t)'=z_{rs}^t\text{[D097]},\qquad
 (i_{rs}^t)'=(z_{rs}^t)^{-1}\text{[D098]}.
\end{equation*}
```

 [D097](../diagram-index.md#d097); [D098](../diagram-index.md#d098)

 The diagrammatic presentation is proved later; for now these pictures (and similar ones below) simply record the conventions used in the calculation below.

The vertices choose the individual summands of a tensor product. For $r,s\in\mathcal L_G$, let $\operatorname{Out}(r,s)$ be the set of summands of $r\otimes s$. Each summand has multiplicity one. Choose projections and inclusions 

```latex
p_{rs}^{t}:r\otimes s\longrightarrow t,\qquad
 i_{rs}^{t}:t\longrightarrow r\otimes s
 \qquad(t\in\operatorname{Out}\big(r,s\big))
```

 such that


<a id="eq-resolution"></a>


```latex
\begin{equation}
p_{rs}^{t}i_{rs}^{u}=\delta_{t,u}\operatorname{id}_t,
 \qquad
 \sum_{t\in\operatorname{Out}(r,s)}i_{rs}^{t}p_{rs}^{t}=\operatorname{id}_{rs}.
\end{equation}
```

 In the first formula a term with $t\ne u$ means the zero map $u\to t$.

Set $p_{mm}^{a}=p_a$ and $i_{mm}^{a}=i_a$. When either tensor factor is $1$, take $p_{1s}^{s},i_{1s}^{s},p_{s1}^{s},i_{s1}^{s}$ to be identities. The maps $p_1:mm\to1$ and $i_1:1\to mm$ remain nontrivial vertices.

For three inputs, the left and right trees give two decompositions. Let $P_e^L=p_{et}^{u}(p_{rs}^{e}\otimes\operatorname{id}_t)$ and $P_f^R=p_{rf}^{u}(\operatorname{id}_r\otimes p_{st}^{f})$. Let $I_e^L,I_f^R$ be the reverse composites of the chosen inclusions. Our convention for the associator matrix is


<a id="eq-f-convention"></a>


```latex
\begin{equation}
F^{rst;u}_{f,e}\operatorname{id}_u=P_f^R\,\alpha_{r,s,t}\,I_e^L,
 \qquad \alpha_{r,s,t}:(rs)t\longrightarrow r(st).
\end{equation}
```

 Thus columns correspond to left channels and rows to right channels. The associator and its inverse are


<a id="eq-alpha-reconstruction"></a>


```latex
\begin{equation}
\alpha_{r,s,t}=\sum_{u,e,f}F^{rst;u}_{f,e}I_f^RP_e^L,
 \qquad
 \alpha_{r,s,t}^{-1}=\sum_{u,e,f}(F^{rst;u})^{-1}_{e,f}I_e^LP_f^R.
\end{equation}
```

 After transporting [Equation 4A.5](../paper.md#eq-alpha-reconstruction) to the word strictification, both bracketings have the same boundary word. In these pictures the associator is recorded by a change of tree:


<a id="eq-two-tree-moves"></a>


```latex
\begin{equation}
I_e^L=\sum_f F^{rst;u}_{f,e}I_f^R,
 \qquad
 P_e^L=\sum_f\bigl((F^{rst;u})^{-1}\bigr)_{e,f}P_f^R.
\end{equation}
```


<a id="prop-gauge"></a>


**Lemma 4A.7.** (Change of vertex bases) [Source](../source.tex#L2533); [PDF p. 18](../source.pdf#page=18).


Choose $z_{rs}^t\in k^\times$ for every admissible vertex, with $z_{1s}^{s}=z_{s1}^{s}=1$. Under $p_{rs}^t\mapsto z_{rs}^t p_{rs}^t$ and $i_{rs}^t\mapsto(z_{rs}^t)^{-1}i_{rs}^t$, the coefficients become


<a id="eq-gauge-f"></a>


```latex
\begin{equation}
(F')^{rst;u}_{f,e}
 =\frac{z_{st}^{f}z_{rf}^{u}}{z_{rs}^{e}z_{et}^{u}}F^{rst;u}_{f,e}.
\end{equation}
```


**Proof.**

In [Equation 4A.4](../paper.md#eq-f-convention), $P_f^R$ contributes $z_{st}^{f}z_{rf}^{u}$ and $I_e^L$ contributes $(z_{rs}^{e}z_{et}^{u})^{-1}$. The factors cancel in $p_{rs}^ti_{rs}^t$, so [Equation 4A.3](../paper.md#eq-resolution) is preserved.

*End of proof.*


<a id="section-4b"></a>

### 4B. Normalizing the vertices

<!-- Source: source.tex line 2551; PDF page 18. -->


Name the eight coefficient types before choosing the bases:


<a id="eq-cl-raw"></a>


```latex
\begin{equation}
\begin{gathered}
 \omega(a,b,c)=F^{abc;abc},\quad
 u(a,b)=F^{abm;m},\quad v(a,b)=F^{mab;m},\quad
 \chi(a,b)=F^{amb;m},\\
 B(a,x)=F^{amm;x},\quad d(a,x)=F^{mam;x},\quad
 E(a,x)=F^{mma;x},\quad T_{y,x}=F^{mmm;m}_{y,x}.
\end{gathered}
\end{equation}
```

 Here $\omega$ is the black cocycle of [Section 2](../paper.md#sec-pointed) in the chosen vertex bases. The variables $a,b,c,x,y$ lie in $G$, and we suppress the unique channel indices of scalar entries. Each coefficient other than an entry of $T$ is nonzero. The matrix $T$ is invertible, but some entries could initially be zero. It occurs because each bracketing of $mmm$ contains $|G|$ copies of $m$; every other triple is multiplicity-free. At this stage, $\chi$ is just a function.

For the pentagon, we start at $(((rs)t)u)$ with first two internal labels $e,f$ and end at $r(s(tu))$ with last two internal labels $k,l$. If $v$ is the total output, the equation is


<a id="eq-component-pentagon"></a>


```latex
\begin{equation}
\sum_h F^{stu;l}_{k,h}F^{rhu;v}_{l,f}F^{rst;f}_{h,e}
 =F^{rsk;v}_{l,e}F^{etu;v}_{k,f}.
\end{equation}
```

 The sum is over the possible labels of $s\otimes t$; a coefficient with inadmissible indices is zero. The three factors on the left reassociate the first three inputs, the root, and the last three inputs. The right side passes through $(rs)(tu)$.

Next, recall the absorption vertices 

```latex
\text{[D099]},\qquad
 \text{[D100]},\qquad
 \text{[D101]},\qquad
 \text{[D102]}.
```

 [D099](../diagram-index.md#d099); [D100](../diagram-index.md#d100); [D101](../diagram-index.md#d101); [D102](../diagram-index.md#d102)

 The pentagon with three black labels and one red label first removes the freedom in the black cocycle.


<a id="lem-absorption-cocycle"></a>


**Lemma 4B.3.** (Trivializing the black cocycle) [Source](../source.tex#L2593); [PDF p. 19](../source.pdf#page=19).


Choose multiplication and absorption bases, and let $u(a,b)\in k^\times$ be the coefficient of $\alpha_{a,b,m}$. Then 

```latex
\omega(a,b,c)u(a,bc)u(b,c)=u(ab,c)u(a,b),
 \qquad
 \omega=d(u^{-1}).
```

 Hence rescaling the black vertices by $z(a,b)=u(a,b)$ makes $\omega=1$ and all coefficients $u(a,b)=1$.

**Proof.**

The $(a,b,c,m)$ pentagon is 

```latex
\begin{equation*}
\text{[D103]}
\end{equation*}
```

 [D103](../diagram-index.md#d103)

 The product along the upper path is $\omega(a,b,c)u(a,bc)u(b,c)$, while the lower path gives $u(ab,c)u(a,b)$. Hence $\omega(a,b,c)u(a,bc)u(b,c)=u(ab,c)u(a,b)$, so $\omega=d(u^{-1})$. Rescaling the black multiplication vertices by $z(a,b)=u(a,b)$ gives $\omega'=\omega\,du=1$ and $u'(a,b)=1$.

*End of proof.*

The remaining rescalings make five of the eight types equal to $1$.


<a id="lem-cl-normal"></a>


**Lemma 4B.4.** (Normal basis) [Source](../source.tex#L2623); [PDF p. 19](../source.pdf#page=19).


The vertex bases can be chosen so that


<a id="eq-cl-normal"></a>


```latex
\begin{equation}
\omega=u=v=B=E=1.
\end{equation}
```


**Proof.**

All changes below rescale a projection and inversely rescale its inclusion, as in [Lemma 4A.7](../paper.md#prop-gauge). First use [Lemma 4B.3](../paper.md#lem-absorption-cocycle): set $z_{ab}^{ab}=u(a,b)$ and leave the other vertex scalars equal to $1$. This makes both $\omega$ and $u$ equal to $1$. No assumption on the initial black cocycle is needed.

In these bases, the pentagon on $(a,b,m,m)$ gives 

```latex
B(ab,x)=B(a,x)B(b,a^{-1}x).
```

 Put $h(x)=B(x,x)$. Taking $b=a^{-1}x$ shows that $B(a,x)=h(x)/h(a^{-1}x)$. Rescale the channel vertices by 

```latex
\begin{equation*}
p_x'=h(x)\text{[D104]},\qquad
 i_x'=h(x)^{-1}\text{[D105]}.
\end{equation*}
```

 [D104](../diagram-index.md#d104); [D105](../diagram-index.md#d105)

 Then $B'(a,x)=h(a^{-1}x)B(a,x)/h(x)=1$.

The $(a,m,m,b)$ pentagon now reads $E(b,x)=E(b,a^{-1}x)$, so $E(b,x)=E(b,1)$ is independent of $x$. Set $z_{mb}^{m}=E(b,1)^{-1}$. This makes $E=1$ and leaves $\omega=u=B=1$. Finally the $(m,m,a,b)$ pentagon gives $v(a,b)=1$. Every rescaling respects the unit vertices.

*End of proof.*

The two mixed splitting relations in the normal basis are


<a id="eq-cl-mixed-pictures"></a>


```latex
\begin{equation}
\begin{aligned}
 \text{[D106]}
 =\chi(a,b)\text{[D107]},\quad
 \text{[D108]}
 =d(a,x)\text{[D109]}.
\end{aligned}
\end{equation}
```

 [D106](../diagram-index.md#d106); [D107](../diagram-index.md#d107); [D108](../diagram-index.md#d108); [D109](../diagram-index.md#d109)

 These are associator relations, with no crossings.


<a id="section-4c"></a>

### 4C. The mixed pentagons

<!-- Source: source.tex line 2667; PDF page 20. -->


The normalized coefficients leave only $\chi$, $d$ and $T$ to determine.


<a id="lem-pentagon-table"></a>


**Lemma 4C.1.** (Pentagon equations) [Source](../source.tex#L2672); [PDF p. 20](../source.pdf#page=20).


In the normal basis [Equation 4B.5](../paper.md#eq-cl-normal), the pentagon is equivalent to the equations in [Table 1](../paper.md#tab-pentagon-equations).


<a id="tab-pentagon-equations"></a>


| inputs | pentagon equation |
| --- | --- |
| $abcd,\ abcm,\ mabc$ | $1=1$ |
| $abmm,\ ammb,\ mmab$ | $1=1$ |
| $abmc$ | $\chi(ab,c)=\chi(a,c)\chi(b,c)$ |
| $ambc$ | $\chi(a,bc)=\chi(a,b)\chi(a,c)$ |
| $ambm$ | $d(b,x)=\chi(a,b)d(b,a^{-1}x)$ |
| $mabm$ | $d(ab,x)=d(a,x)d(b,x)$ |
| $mamb$ | $d(a,x)=d(a,xb^{-1})\chi(a,b)$ |
| $ammm$ | $T_{y,a^{-1}x}=\chi(a,y)T_{y,x}$ |
| $mamm$ | $d(a,x)T_{ay,x}=T_{y,x}$ |
| $mmam$ | $T_{y,xa}d(a,y)=T_{y,x}$ |
| $mmma$ | $T_{ya^{-1},x}=\chi(x,a)T_{y,x}$ |
| $mmmm$ | $\displaystyle\sum_b T_{c,b}d(b,x)T_{b,a}=\delta_{ac,x}$ |

**Table caption.** Pentagon equations in the normal basis. All group variables range over $G$. For two or four $m$-inputs, $x$ is the total output; for three $m$-inputs, $x,y$ are the initial and final group channels.

**Proof.**

Substitute the eight types [Equation 4B.1](../paper.md#eq-cl-raw) into [Equation 4B.2](../paper.md#eq-component-pentagon). A quadruple with zero or four group inputs has respectively a sum or a single scalar in each output block. In the other rows, admissibility fixes the intermediate channels. All normalized coefficients are $1$. For example, on $(a,b,m,c)$ the long path has coefficients $1,\chi(a,c),\chi(b,c)$, while the short path has $\chi(ab,c),1$. On $(m,m,m,m)$, with total output $x$, the long path sums over the middle-pair channel $b$ and contributes $T_{c,b}d(b,x)T_{b,a}$. The short path is admissible precisely when $ac=x$, with both coefficients $1$. The other rows are read in the same way. Together they cover all $2^4=16$ input patterns.

Here is one of these cases spelled out; the others are similar. The $(a,b,m,c)$ pentagon has the following splitting trees: 

```latex
\begin{equation*}
\text{[D110]}
\end{equation*}
```

 [D110](../diagram-index.md#d110)

 The product along the upper path is $\chi(a,c)\chi(b,c)$; along the lower path it is $\chi(ab,c)$. The $(a,m,b,c)$ row gives multiplicativity in the second variable. Thus $\chi$ is a bicharacter, normalized by $\chi(1,a)=\chi(a,1)=1$.

*End of proof.*

The one-red pentagons make $\chi$ multiplicative. The three-red pentagons then determine $T$ up to one scalar and force symmetry.


<a id="lem-cl-fourier-form"></a>


**Lemma 4C.2.** (Bicharacter and recoupling matrix) [Source](../source.tex#L2734); [PDF p. 21](../source.pdf#page=21).


The function $\chi$ is a symmetric bicharacter. There is a nonzero scalar $\tau$ such that


<a id="eq-cl-fourier-form"></a>


```latex
\begin{equation}
T_{y,x}=\tau\chi(x,y)^{-1}.
\end{equation}
```

 Moreover,


<a id="eq-cl-symmetry"></a>


```latex
\begin{equation}
d(a,x)=\chi(x,a)=\chi(a,x).
\end{equation}
```


**Proof.**

The $abmc$ and $ambc$ rows of [Table 1](../paper.md#tab-pentagon-equations) make $\chi$ multiplicative in both variables, and the unit vertices give $\chi(1,a)=\chi(a,1)=1$.

The $ammm$ and $mmma$ rows give 

```latex
T_{y,a}=\chi(a,y)^{-1}T_{y,1},
 \qquad
 T_{a,1}=T_{1,1}.
```

 Hence [Equation 4C.3](../paper.md#eq-cl-fourier-form) holds with $\tau=T_{1,1}\neq0$.

The two remaining three-$m$ pentagons are 

```latex
\text{[D111]}
,
 \text{[D112]}.
```

 [D111](../diagram-index.md#d111); [D112](../diagram-index.md#d112)

 Reading the two routes gives 

```latex
d(a,x)=\frac{T_{y,x}}{T_{ay,x}}=\chi(x,a),
 \qquad
 d(a,y)=\frac{T_{y,x}}{T_{y,xa}}=\chi(a,y).
```

 Thus [Equation 4C.4](../paper.md#eq-cl-symmetry) holds, and $\chi$ is symmetric.

*End of proof.*


<a id="section-4d"></a>

### 4D. Nondegeneracy and abelianity

<!-- Source: source.tex line 2776; PDF page 21. -->


Invertibility of $T$ means that distinct channels must remain distinguishable after recoupling.


<a id="prop-cl-abelian"></a>


**Proposition 4D.1.** [Source](../source.tex#L2781); [PDF p. 21](../source.pdf#page=21).


The bicharacter $\chi$ is nondegenerate and $G$ is abelian.

**Proof.**

If $\chi(a,b)=\chi(c,b)$ for every $b$, then [Equation 4C.3](../paper.md#eq-cl-fourier-form) makes columns $a,c$ of $T$ equal. Since $T$ is invertible, $a=c$. Thus $\chi$ is nondegenerate.

For abelianity, multiplicativity gives $\chi(ab,-)=\chi(ba,-)$, hence 

```latex
\begin{equation*}
\text{[D113]}
 =\sum_{y\in G}\frac{\tau}{\chi(ab,y)}
       \text{[D114]}
 =\text{[D115]}.
\end{equation*}
```

 [D113](../diagram-index.md#d113); [D114](../diagram-index.md#d114); [D115](../diagram-index.md#d115)

 Contracting with $P_{ab}^L$ gives 

```latex
\operatorname{id}_m
 =P_{ab}^LI_{ab}^L
 =P_{ab}^LI_{ba}^L
 =\delta_{ab,ba}\operatorname{id}_m.
```

 Since $m\ne0$, we have $ab=ba$.

*End of proof.*

From now on write $A=G$ and $N=|A|$.


<a id="ex-cl-s3"></a>


**Example 4D.2.** (A nonabelian fusion ring) [Source](../source.tex#L2810); [PDF p. 22](../source.pdf#page=22).


Take $G=S_3$. Every character $G\to\mathbb C^\times$ is trivial on $h=(123)\in[G,G]$. Hence any bicharacter would satisfy $\chi(h,b)=\chi(1,b)=1$ for all $b$. The proposed recoupling would identify 

```latex
\begin{equation*}
\text{[D116]}
 =\sum_{b\in S_3}\tau\,
      \text{[D117]}
 =\text{[D118]}.
\end{equation*}
```

 [D116](../diagram-index.md#d116); [D117](../diagram-index.md#d117); [D118](../diagram-index.md#d118)

 Contract with $P_h^L$: the two sides give $\operatorname{id}_m$ and $0$. Thus these associative fusion rules have no fusion category realization over $\mathbb C$.


<a id="ex-cl-failures"></a>


**Example 4D.3.** (Nondegeneracy and symmetry) [Source](../source.tex#L2826); [PDF p. 22](../source.pdf#page=22).


Work over $\mathbb C$. For $A=G_2=\{1,g\}$, the trivial bicharacter would give $T=\tau\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$. Its two columns agree, so recoupling would send $I_1^L-I_g^L$ to zero. Nondegeneracy does not imply symmetry. On $A=(\mathbb F_2)^2$, let $\chi(x,y)=(-1)^{x^{\mathsf T}By}$ with $B=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$. This is a nondegenerate bicharacter, but $\chi(e_1,e_2)=-1$ and $\chi(e_2,e_1)=1$. The two pentagons in the proof of [Lemma 4C.2](../paper.md#lem-cl-fourier-form) would require $d(e_1,e_2)$ to equal both $1$ and $-1$. An invertible Fourier matrix alone is therefore insufficient.


<a id="section-4e"></a>

### 4E. The Fourier matrix and the four-red pentagon

<!-- Source: source.tex line 2841; PDF page 22. -->


By [Lemma 4C.2](../paper.md#lem-cl-fourier-form), the three-red recoupling matrix is 

```latex
F_{b,a}=\tau\chi(a,b)^{-1}.
```

 We call $F$ the Fourier matrix. (In the normal basis, $F=T$.) Only the four-red pentagon remains; character orthogonality will determine its normalization.


<a id="lem-fourier"></a>


**Lemma 4E.1.** (The Fourier matrix) [Source](../source.tex#L2850); [PDF p. 22](../source.pdf#page=22).


For $a,c\in A$,


<a id="eq-orthogonality"></a>


```latex
\begin{equation}
\sum_{b\in A}\chi(ac^{-1},b)=N\delta_{a,c}.
\end{equation}
```

 If $N\tau^2=1$, then 

```latex
(F^{-1})_{a,b}=\tau\chi(a,b).
```

 Moreover $F^2=J$, where $J_{c,a}=\delta_{c,a^{-1}}$, and hence $F^4=I$.

**Proof.**

If $a=c$, every summand in [Equation 4E.2](../paper.md#eq-orthogonality) is $1$. Otherwise choose $z$ with $\chi(ac^{-1},z)\ne1$; replacing $b$ by $zb$ multiplies the sum by this scalar, so the sum is zero. Under the assumption $N\tau^2=1$, the matrix with entries $\tau\chi(a,b)$ is therefore the inverse of $F$. Contracting a splitting tree with its fusion tree expresses the same identity: 

```latex
\begin{equation*}
\text{[D119]}
 =\tau^2\sum_b\chi(a,b)\chi(c,b)^{-1}\,\text{[D120]}
 =\delta_{a,c}\,\text{[D121]}.
\end{equation*}
```

 [D119](../diagram-index.md#d119); [D120](../diagram-index.md#d120); [D121](../diagram-index.md#d121)

 Multiplying two copies of $F$ gives $\tau^2\sum_b\chi(ac,b)^{-1}=\delta_{c,a^{-1}}$, proving $F^2=J$ and $F^4=I$. Two opposite tree moves use $F^{-1}F$, not $F^2$.

*End of proof.*


<a id="prop-cl-tau"></a>


**Proposition 4E.3.** (The normalization) [Source](../source.tex#L2881); [PDF p. 22](../source.pdf#page=22).


The remaining condition on the normal associators is $N\tau^2=1$. Conversely, a symmetric nondegenerate bicharacter on a finite abelian group, together with such a $\tau$, satisfies all sixteen pentagons in [Table 1](../paper.md#tab-pentagon-equations).

**Proof.**

The four-$m$ pentagon is

[D122: drawing](../diagram-index.md#d122)

where $a$ is the initial pair channel, $c$ the final pair channel, $x$ the total output, and $b$ is summed along the three-step path.

First take $a=c=x=1$. Since $T_{1,b}=T_{b,1}=\tau$ and $d(b,1)=1$, the two routes give


<a id="eq-cl-tau-forced"></a>


```latex
\begin{equation}
1=\sum_{b\in A}T_{1,b}d(b,1)T_{b,1}
   =\sum_{b\in A}\tau^2=N\tau^2.
\end{equation}
```


For arbitrary channels, the three-step path has coefficient 

```latex
\sum_b F_{c,b}\chi(b,x)F_{b,a}
 =\tau^2\sum_b
   \chi(a,b)^{-1}\chi(b,x)\chi(b,c)^{-1}
 =\delta_{c,a^{-1}x},
```

 by [Equation 4E.2](../paper.md#eq-orthogonality). The other path has coefficient $1$ precisely when $ac=x$, so the two routes agree.

For the converse, multiplicativity checks the one-$m$ and two-$m$ rows of [Table 1](../paper.md#tab-pentagon-equations). Substituting 

```latex
T_{y,x}=\frac{\tau}{\chi(x,y)},
 \qquad
 d(a,x)=\chi(a,x)
```

 checks the four three-$m$ rows, while the remaining normalized rows are identities. Hence all pentagons hold. In particular, $N\ne0$ in $k$; there are two choices of $\tau$ when $\operatorname{char}k\ne2$, and one in characteristic $2$.

*End of proof.*


<a id="ex-z3-recoupling"></a>


**Example 4E.5.** (Recoupling for $\Z/3\Z$) [Source](../source.tex#L2926); [PDF p. 23](../source.pdf#page=23).


Work over $\mathbb C$. Let 

```latex
A=\langle g\mid g^3=1\rangle,\qquad
 \zeta=e^{2\pi i/3},\qquad
 \chi(g^j,g^k)=\zeta^{jk},\qquad
 \tau=\frac{\nu}{\sqrt3},
```

 where $\nu\in\{1,-1\}$. In the order $(1,g,g^2)$, 

```latex
F=\frac{\nu}{\sqrt3}
 \begin{pmatrix}
 1&1&1\\
 1&\zeta^2&\zeta\\
 1&\zeta&\zeta^2
 \end{pmatrix},
 \qquad
 F^{-1}=\frac{\nu}{\sqrt3}
 \begin{pmatrix}
 1&1&1\\
 1&\zeta&\zeta^2\\
 1&\zeta^2&\zeta
 \end{pmatrix}.
```


For example, the mixed move is 

```latex
\text{[D123]}
 =\zeta^2\text{[D124]},
```

 [D123](../diagram-index.md#d123); [D124](../diagram-index.md#d124)

 whereas the reversed splitting move has coefficient $\zeta$. Likewise, 

```latex
P_g^L=\frac{\nu}{\sqrt3}
       (P_1^R+\zeta P_g^R+\zeta^2P_{g^2}^R),
 \qquad
 I_g^L=\frac{\nu}{\sqrt3}
       (I_1^R+\zeta^2I_g^R+\zeta I_{g^2}^R).
```

 Thus 

```latex
P_g^LI_g^L=\frac13(1+1+1)\operatorname{id}_m=\operatorname{id}_m,
```

 whereas using the same Fourier coefficients in both directions would give $\frac13(1+\zeta+\zeta^2)=0$.

The same cancellation appears in the simplest Fourier bubbles: 

```latex
\text{[D125]}
 =\frac{1+1+1}{3}\text{[D126]}
 =\text{[D127]},
 \qquad
 \text{[D128]}
 =\frac{1+\zeta+\zeta^2}{3}\text{[D129]}
 =0.
```

 [D125](../diagram-index.md#d125); [D126](../diagram-index.md#d126); [D127](../diagram-index.md#d127); [D128](../diagram-index.md#d128); [D129](../diagram-index.md#d129)


Finally, take initial channel $g$ and total output $1$ in the four-$m$ pentagon. Along the long route, 

```latex
\begin{aligned}
 \text{[D130]}
 &=\frac{\nu}{\sqrt3}\sum_{j=0}^2\zeta^{-j}
       \text{[D131]}
 =\frac{\nu}{\sqrt3}\sum_{j=0}^2\zeta^{-j}
       \text{[D132]}\\
 &=\sum_{k=0}^2
   \left(\frac13\sum_{j=0}^2\zeta^{-j(1+k)}\right)
       \text{[D133]}
 =\text{[D134]}.
\end{aligned}
```

 [D130](../diagram-index.md#d130); [D131](../diagram-index.md#d131); [D132](../diagram-index.md#d132); [D133](../diagram-index.md#d133); [D134](../diagram-index.md#d134)

 The short route is 

```latex
\text{[D135]}
 =\text{[D136]}
 =\text{[D137]}.
```

 [D135](../diagram-index.md#d135); [D136](../diagram-index.md#d136); [D137](../diagram-index.md#d137)

 Thus both routes give the same tree with coefficient $1$.

<a id="ai-statement-061"></a>


**Example 4E.6.** (The cyclic group of order four) [Source](../source.tex#L3006); [PDF p. 24](../source.pdf#page=24).


Work over $\mathbb C$. For $A=\mathbb Z/4\mathbb Z$ in additive notation, set $\chi(j,k)=i^{jk}$ and $\tau=\nu/2$. The Fourier matrix is


<a id="eq-z4"></a>


```latex
\begin{equation}
F=\frac{\nu}{2}
 \begin{pmatrix}
 1&1&1&1\\1&-i&-1&i\\1&-1&1&-1\\1&i&-1&-i
 \end{pmatrix}.
\end{equation}
```

 Its square is the permutation $j\mapsto-j$, exchanging $1$ and $3$ and fixing $0,2$.

We can now summarize the local calculation. The pentagon forces the group $G$ to be abelian, the function $\chi$ to be a symmetric nondegenerate bicharacter, and the three-red recoupling matrix to be $F_{b,a}=\tau\chi(a,b)^{-1},
 |G|\tau^2=1$. After our choice of vertex bases, all remaining associators are determined by this data. Thus we have recovered the usual Tambara--Yamagami recoupling calculus in our conventions, that we wrap up now.

### Classification {#classification .unnumbered}

The parameters are read from the $amb$ move in [Equation 4B.6](../paper.md#eq-cl-mixed-pictures) and the unit-channel overlap


<a id="eq-cl-tau-overlap"></a>


```latex
\begin{equation}
P_1^R\alpha_{m,m,m}I_1^L=\text{[D138]}=\tau\text{[D139]}.
\end{equation}
```

 [D138](../diagram-index.md#d138); [D139](../diagram-index.md#d139)

 Here $p_1i_1=\operatorname{id}_1$; no choice of cup or cap is involved.


<a id="lem-cl-invariants"></a>


**Lemma 4E.9.** [Source](../source.tex#L3038); [PDF p. 24](../source.pdf#page=24).


With the unit vertices fixed, $\chi(a,b)$ and $T_{1,1}$ are invariant under arbitrary vertex rescalings.

**Proof.**

The rescaling factors in [Equation 4A.8](../paper.md#eq-gauge-f) are respectively 

```latex
\begin{equation*}
\frac{z_{mb}^{m}z_{am}^{m}}{z_{am}^{m}z_{mb}^{m}}=1,
 \qquad
 \frac{z_{mm}^{1}z_{m1}^{m}}{z_{mm}^{1}z_{1m}^{m}}=1.
\end{equation*}
```

 Use $z_{m1}^{m}=z_{1m}^{m}=1$ in the second factor. The projection and inclusion in [Equation 4E.8](../paper.md#eq-cl-tau-overlap) acquire reciprocal scalars, so vertex rescaling cannot remove $\tau$.

*End of proof.*


<a id="thm-cl-classification"></a>


**Theorem 4E.10.** (Classification) [Source](../source.tex#L3054); [PDF p. 25](../source.pdf#page=25).


Let $|G|>1$. The rules in [Equation 1A.1](../paper.md#eq-fusion), with the group identity as tensor unit, admit a finite semisimple $k$-linear monoidal category precisely when $G$ is abelian and $|G|\ne0$ in $k$. Every such category is automatically rigid and is monoidally equivalent to $\operatorname{TY}(A,\chi,\tau)$ for a symmetric nondegenerate bicharacter $\chi$ and $|A|\tau^2=1$.

Two data give $k$-linearly monoidally equivalent categories if and only if there is a group isomorphism $f:A\to A'$ such that


<a id="eq-cl-isometry"></a>


```latex
\begin{equation}
\chi'\big(f(a),f(b)\big)=\chi(a,b)\quad(a,b\in A),\qquad \tau'=\tau.
\end{equation}
```


**Proof.**

[Lemma 4B.4](../paper.md#lem-cl-normal) and [Lemma 4C.2](../paper.md#lem-cl-fourier-form), together with [Proposition 4D.1](../paper.md#prop-cl-abelian) and [Proposition 4E.3](../paper.md#prop-cl-tau), prove necessity and determine all eight coefficient types in the normal basis.

Conversely, the displayed formulas define associators on the semisimple category with simple labels $A\sqcup\{m\}$. The scalar and permutation blocks are invertible. The remaining block has inverse $(T^{-1})_{x,y}=\tau\chi(x,y)$ by [Lemma 4E.1](../paper.md#lem-fourier). [Proposition 4E.3](../paper.md#prop-cl-tau) proves the pentagon, and the unit conventions prove the triangle.

For rigidity, take $a^*=a^{-1}$, $m^*=m$ and 

```latex
\operatorname{coev}_a=i_{a,a^{-1}}^1,\quad \operatorname{ev}_a=p_{a^{-1},a}^1,
 \qquad \operatorname{coev}_m=i_1,\quad \operatorname{ev}_m=\tau^{-1}p_1.
```

 The group-labelled snakes have coefficient $1$. The two $m$-snakes have coefficients $\tau^{-1}T_{1,1}$ and $\tau^{-1}(T^{-1})_{1,1}$, both equal to $1$. Duality extends to finite direct sums, so this is a fusion category over $k$.

To obtain such data whenever $|A|\ne0$ in $k$, write $A=\prod_j\mathbb Z/n_j\mathbb Z$ and choose a primitive $n_j$-th root $\zeta_j\in k$. Such roots exist because $k$ is algebraically closed and each $n_j$ is prime to its characteristic. Then $\chi(x,y)=\prod_j\zeta_j^{x_jy_j}$ is symmetric and nondegenerate. Algebraic closure also supplies $\tau$ with $|A|\tau^2=1$.

A monoidal equivalence must send invertible simples to invertible simples, inducing $f:A\to A'$, and must send the unique noninvertible simple $m$ to $m'$. After this relabelling, its effect on the one-dimensional vertex spaces is a collection of nonzero scalars. The unit can be normalized, so [Lemma 4E.9](../paper.md#lem-cl-invariants) forces [Equation 4E.11](../paper.md#eq-cl-isometry). Conversely, such an $f$ relabels every vertex and channel. All associator coefficients then agree, giving a monoidal equivalence.

*End of proof.*

For fixed $A$, we therefore take symmetric nondegenerate bicharacters up to $\operatorname{Aut}(A)$, together with one choice of $\tau$ in characteristic $2$ and two otherwise, as in [[TY98](../paper.md#bib-taya-fusion-rules)] and [[Lip10](../paper.md#bib-li-generalized-ty), Example 4.6].

When $A=\{1\}$, the same calculation gives $\tau^2=1$ and $\alpha_{m,m,m}=\tau\operatorname{id}_m$. Here $m^2=1$, giving one pointed category on $\mathbb Z/2\mathbb Z$ in characteristic $2$, and two otherwise. In the equivalence argument, $m$ is the unique simple distinct from the tensor unit.

<a id="ai-statement-064"></a>


**Example 4E.12.** (The two order-two data) [Source](../source.tex#L3120); [PDF p. 25](../source.pdf#page=25).


Work over $\mathbb C$. For $A=G_2=\{1,g\}$ with the nondegenerate bicharacter $\chi(g,g)=-1$ we have 

```latex
\begin{equation*}
T=\frac{\nu}{\sqrt2}
   \begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 \text{[D140]}=\frac{\nu}{\sqrt2}\text{[D141]},\qquad \nu=\pm1.
\end{equation*}
```

 [D140](../diagram-index.md#d140); [D141](../diagram-index.md#d141)

 Thus there are two monoidal classes, distinguished by the displayed overlap.


<a id="ex-cl-cyclic"></a>


**Example 4E.13.** (Relabelling a cyclic group) [Source](../source.tex#L3132); [PDF p. 25](../source.pdf#page=25).


Work over $\mathbb C$. Write $A=\mathbb Z/n\mathbb Z$ additively and put $\zeta=e^{2\pi i/n}$. Every bicharacter is $\chi_k(a,b)=\zeta^{kab}$; it is nondegenerate exactly when $\gcd(k,n)=1$. The automorphism $f(a)=ua$, with $u\in(\mathbb Z/n\mathbb Z)^\times$, is an isometry from $\chi_k$ to $\chi_{k'}$ precisely when 

```latex
\begin{equation*}
k\equiv k'u^2\pmod n.
\end{equation*}
```

 On a recoupling diagram this is the simultaneous relabelling 

```latex
\begin{equation*}
\text{[D142]}
   \xmapsto{\ f\ }
 \text{[D143]},\qquad
 \frac{\tau}{\zeta^{kab}}
   =\frac{\tau}{\zeta^{k'(ua)(ub)}}.
\end{equation*}
```

 [D142](../diagram-index.md#d142); [D143](../diagram-index.md#d143)

 Both channel labels must be relabelled. For $n=3$, every unit has square $1$, so $k=1$ and $k=2$ are inequivalent. Together with $\tau=\pm1/\sqrt3$ this gives four monoidal classes. In particular, replacing $\chi$ by $\chi^{-1}$ need not preserve the category. For $n=5$, the two orbits are $\{1,4\}$ and $\{2,3\}$, again giving four classes. For example, $u=2$ identifies $k=1$ with $k'=4$ since $4\cdot2^2\equiv1\pmod5$.

Allowing a nonsemisimple tensor category does not remove the restriction on $|G|$: the same Grothendieck rules already force products of simples to split.


<a id="prop-ty-splitting"></a>


**Proposition 4E.14.** (Splitting the TY products) [Source](../source.tex#L3163); [PDF p. 26](../source.pdf#page=26).


Let $\mathcal T$ be a finite tensor category over $k$ with simples $G\sqcup\{m\}$, where $G$ is a finite group with $|G|>1$, and with multiplication [Equation 1A.1](../paper.md#eq-fusion) in its Grothendieck ring. Then 

```latex
m\otimes m\cong\bigoplus_{g\in G}g.
```

 The full additive subcategory generated by the simples is a TY category. Consequently $G$ is abelian and $|G|\ne0$ in $k$.

**Proof.**

The products $gg^{-1}$, $g^{-1}g$, $gm$ and $mg$ have composition length one. Hence the group simples are invertible and $gm\cong mg\cong m$. Duality permutes the simples and preserves invertibility, so $m^*\cong m$.

For $g\in G$, rigidity gives 

```latex
\operatorname{Hom}(g,mm)\cong\operatorname{Hom}(m^*g,m)\cong k,\qquad
 \operatorname{Hom}(mm,g)\cong\operatorname{Hom}(m,gm^*)\cong k.
```

 Choose nonzero maps $i_g:g\to mm$ and $p_g:mm\to g$. If $p_gi_g=0$, then $g$ occurs both in $\ker p_g$ and in the quotient $g$, contradicting $[mm:g]=1$. After rescaling, $p_gi_g=\operatorname{id}_g$. For $g\ne h$, $\operatorname{Hom}(h,g)=0$, hence $p_gi_h=\delta_{g,h}\operatorname{id}_g$. Therefore the induced maps 

```latex
I:\bigoplus_{g\in G}g\longrightarrow mm,\qquad
 P:mm\longrightarrow\bigoplus_{g\in G}g
```

 satisfy $PI=\operatorname{id}$. Both objects have composition length $|G|$, so $I$ is an isomorphism.

Thus all products of simples split, and their duals are simple. The full additive subcategory generated by them is therefore semisimple, tensor-closed and rigid, with the original tensor unit. Applying [Theorem 4E.10](../paper.md#thm-cl-classification) shows that $G$ is abelian and $|G|\ne0$ in $k$. In particular, if $\operatorname{char}k$ divides $|G|$, then [Equation 4E.4](../paper.md#eq-cl-tau-forced) would give $0=1$.

*End of proof.*

<a id="ai-statement-067"></a>


**Remark 4E.15.** [Source](../source.tex#L3206); [PDF p. 26](../source.pdf#page=26).


[Proposition 4E.14](../paper.md#prop-ty-splitting) says that the products of simples split and their full additive subcategory is TY. It does not assert that every object of the original finite tensor category is semisimple.

For comparison, in characteristic zero the nonsemisimple near-group categories of [[Seb26](../paper.md#bib-se-nonsemisimple-near-group), Sections 2 and 3.1] have a simple projective $Q$ whose square involves projective covers. Their Grothendieck rules are therefore genuinely different from the TY rules considered here.


