# 8. Braidings, twists and closures

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-8"></a>

## 8. Braidings, twists and closures

<!-- Source: source.tex line 5289; PDF page 51. -->


<a id="sec-braiding"></a>


Black crossings were already classified in [Section 2F](../paper.md#sec-semigroup-structures). A crossing involving $m$ must also pass through the absorption and channel vertices.

The local TY braiding classification is due to Siehler [[Sie00](../paper.md#bib-si-braided-near-group)]; here we classify its extension through $\phi$ to the ambient semigroup category.

<a id="ai-statement-129"></a>


**Example 8.1.** (The idempotent black crossing) [Source](../source.tex#L5299); [PDF p. 51](../source.pdf#page=51).


For $E_2=\{1,e\}$ with $e^2=e$, the label $e$ cannot bend, but it can cross: 

```latex
\begin{equation*}
\text{[D430]}=\text{[D431]}=\text{[D432]}\,\text{[D433]}.
\end{equation*}
```

 [D430](../diagram-index.md#d430); [D431](../diagram-index.md#d431); [D432](../diagram-index.md#d432); [D433](../diagram-index.md#d433)

 Indeed, [Equation 2F.9](../paper.md#eq-semigroup-hexagon) gives $b(e,e)=b(e,e)^2$, hence $b(e,e)=1$. Thus crossing and duality already separate in the smallest idempotent example.


<a id="section-8a"></a>

### 8A. Crossings and hexagons

<!-- Source: source.tex line 5310; PDF page 51. -->


Our positive crossing has the lower-left strand passing over the lower-right strand. Write $R_{r,s}^u\operatorname{id}_u=p_{sr}^u c_{r,s}i_{rs}^u$ for its coefficient in channel $u$.

An inverse crossing has reversed boundary order and reciprocal channel scalars. A change of vertex bases as in [Lemma 4A.7](../paper.md#prop-gauge) changes the crossing coefficients by 

```latex
\begin{equation*}
(R')_{r,s}^{u}=\frac{z_{sr}^{u}}{z_{rs}^{u}}R_{r,s}^{u},
\end{equation*}
```

 as follows by substitution in $p_{sr}^u c_{r,s}i_{rs}^u$.

A crossing must pass through a fusion vertex in either direction. In the strict diagram category, the two hexagons are the local moves 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D434]}
 =\text{[D435]}
 \bigl(u\in\operatorname{Out}(s,t)\bigr),\quad
 \text{[D436]}
 =\text{[D437]}
 \bigl(u\in\operatorname{Out}(r,s)\bigr).
\end{aligned}
\end{equation*}
```

 [D434](../diagram-index.md#d434); [D435](../diagram-index.md#d435); [D436](../diagram-index.md#d436); [D437](../diagram-index.md#d437)

 In the categorical model, restoring the brackets gives


<a id="eq-hexagons-with-associators"></a>


```latex
\begin{equation}
\begin{aligned}
 c_{r,s\otimes t}
 &=\alpha^{-1}_{s,t,r}(\operatorname{id}_s\otimes c_{r,t})\alpha_{s,r,t}
   (c_{r,s}\otimes\operatorname{id}_t)\alpha^{-1}_{r,s,t},\\
 c_{r\otimes s,t}
 &=\alpha_{t,r,s}(c_{r,t}\otimes\operatorname{id}_s)\alpha^{-1}_{r,t,s}
   (\operatorname{id}_r\otimes c_{s,t})\alpha_{r,s,t}.
\end{aligned}
\end{equation}
```


An invertible black crossing $st\to ts$ requires $st=ts$, since distinct simples have zero Hom-space. Thus $S$ is commutative. On $\mathcal C_A$, substituting the associators into [Equation 8A.1](../paper.md#eq-hexagons-with-associators) gives $R_{a,b}^{ab}=\chi(a,b)$ and $R_{b,a}^{ab}=\chi(a,b)^{-1}$. Symmetry of $\chi$ therefore gives $\chi(a,b)^2=1$, whence $\chi(a^2,b)=1$ for every $b$. Nondegeneracy implies $a^2=e$.

For $N>1$, this forces $A$ to be a nontrivial elementary abelian $2$-group. Since $N\ne0$ in $k$, we have $\operatorname{char}k\ne2$, $\chi(a,b)\in\{1,-1\}$ and $F=F^{-1}$.


<a id="section-8b"></a>

### 8B. Quadratic refinements and crossings

<!-- Source: source.tex line 5361; PDF page 52. -->


The mixed hexagons determine the two absorption crossings by the same function $q$. Their compatibility with multiplication is the quadratic refinement identity below. The three-red hexagon will determine one further scalar $\beta$.

<a id="ai-statement-130"></a>


**Definition 8B.1.** [Source](../source.tex#L5368); [PDF p. 52](../source.pdf#page=52).


A **quadratic refinement** is a function $q:A\to k^\times$ such that


<a id="eq-q"></a>


```latex
\begin{equation}
q(e)=1,\qquad q(ab)=q(a)q(b)\chi(a,b).
\end{equation}
```

 Choose $\beta\in k^\times$ with


<a id="eq-beta"></a>


```latex
\begin{equation}
\beta^2=\tau G(q),\qquad G(q)=\sum_{a\in A}q(a).
\end{equation}
```

 Putting $b=a$ in [Equation 8B.2](../paper.md#eq-q) gives $q(a)^2=\chi(a,a)$.

Refinements exist over $k$. Choose a basis $a_1,\ldots,a_\ell$ of $A$ over $\mathbb F_2$ and scalars $z_i^2=\chi(a_i,a_i)$. Then 

```latex
q\left(\prod_i a_i^{x_i}\right)
 =\prod_i z_i^{x_i}\prod_{i<j}\chi(a_i,a_j)^{x_ix_j},
 \qquad x_i\in\{0,1\},
```

 satisfies [Equation 8B.2](../paper.md#eq-q). The ratio of two refinements is a character, so there are $|A|$ refinements for fixed $\chi$.


<a id="lem-gauss"></a>


**Lemma 8B.4.** [Source](../source.tex#L5391); [PDF p. 52](../source.pdf#page=52).


The refinement satisfies $q(a)^4=1$, and 

```latex
\begin{equation*}
\sum_b q(b)\chi(t,b)=\frac{G(q)}{q(t)},\qquad
 G(q^{-1})G(q)=N.
\end{equation*}
```

 In particular [Equation 8B.3](../paper.md#eq-beta) has two solutions if $\operatorname{char}k\ne2$, and one in characteristic $2$ (where $A=\{e\}$).

**Proof.**

The values follow from $q(a)^2=\chi(a,a)$. For the first identity use $q(tb)=q(t)q(b)\chi(t,b)$ and sum over $b$. For the second, substitute $a=tb$ in $G(q)G(q^{-1})$ to obtain 

```latex
\sum_{t,b}q(tb)q(b)^{-1}
 =\sum_t q(t)\sum_b\chi(t,b)=N.
```

 Since $N\ne0$, the Gauss sum is nonzero. Algebraic closure gives two roots for $\beta$ outside characteristic $2$, and one in characteristic $2$. Over $\mathbb C$, $q^{-1}=\overline q$ also gives $|G(q)|^2=N$.

*End of proof.*

For commutative $S$ and $s,t\in S$, the candidate crossings determined by $q,\beta$ are 

```latex
\begin{align*}
\text{[D438]}&=\chi\big(\phi(s),\phi(t)\big)\text{[D439]},\quad
 \text{[D440]}=q\big(\phi(s)\big)\text{[D441]},\\[1ex]
 \text{[D442]}&=q\big(\phi(s)\big)\text{[D443]},\quad
 \text{[D444]}=\sum_{a\in A}\beta q(a)^{-1}\text{[D445]}.
\end{align*}
```

 [D438](../diagram-index.md#d438); [D439](../diagram-index.md#d439); [D440](../diagram-index.md#d440); [D441](../diagram-index.md#d441); [D442](../diagram-index.md#d442); [D443](../diagram-index.md#d443); [D444](../diagram-index.md#d444); [D445](../diagram-index.md#d445)


<a id="thm-braid"></a>


**Theorem 8B.5.** (Braiding classification) [Source](../source.tex#L5421); [PDF p. 52](../source.pdf#page=52).


The category $\mathcal C_S$ admits a braiding precisely when $S$ is commutative and $a^2=e$ for every $a\in A$. All braidings in the fixed normal gauge are parametrized by [Equation 8B.2](../paper.md#eq-q)--[Equation 8B.3](../paper.md#eq-beta), with


<a id="eq-r"></a>


```latex
\begin{equation}
\begin{gathered}
 R_{s,t}^{st}=\chi\big(\phi(s),\phi(t)\big),\qquad
 R_{s,m}^{m}=R_{m,s}^{m}=q\big(\phi(s)\big)\quad(s,t\in S),\\
 R_{m,m}^{a}=r(a):=\beta q(a)^{-1}\quad(a\in A).
\end{gathered}
\end{equation}
```

 When $S$ is commutative, restriction to $\mathcal C_A$ is a bijection on braidings. For $N>1$ there are $2|A|$ choices for fixed data, labels and normal basis, before equivalences.

**Proof.**

On $\mathcal C_A$, the two absorptions have the same scalar $q$. The other mixed equations give [Equation 8B.2](../paper.md#eq-q) and


<a id="eq-mixed-hex"></a>


```latex
\begin{equation}
q(a)r(ab)=\chi(a,b)r(b).
\end{equation}
```

 Setting $b=e$ gives $r(a)=\beta/q(a)$ with $\beta=r(e)$. Indeed, $q(a)\beta/q(ab)=\beta\chi(a,b)/q(b)$.

For three $m$-strands, put $Q=\operatorname{diag}(q(a))$ and $R=\operatorname{diag}(r(a))$. The hexagon becomes


<a id="eq-hex-mmm"></a>


```latex
\begin{equation}
FQF=RFR.
\end{equation}
```

 Entry by entry, [Lemma 8B.4](../paper.md#lem-gauss) gives 

```latex
\begin{equation*}
(FQF)_{a,c}=\tau^2\sum_b q(b)\chi(ac,b)
 =\frac{\tau^2G(q)}{q(ac)}
 =\frac{\tau\beta^2\chi(a,c)}{q(a)q(c)}=(RFR)_{a,c}.
\end{equation*}
```

 Conversely, its $a=c=e$ entry forces [Equation 8B.3](../paper.md#eq-beta). Substitution for the seven input types other than $mmm$ gives [Equation 8B.2](../paper.md#eq-q), $q(a)^2=\chi(a,a)$ and [Equation 8B.7](../paper.md#eq-mixed-hex). This gives the TY crossings of [[Sie00](../paper.md#bib-si-braided-near-group), Theorem 1.2].

Write $b(s,t)=R_{s,t}^{st}$, $L(s)=R_{s,m}^m,R(s)=R_{m,s}^m$. The first hexagon on $(s,t,m)$, with $tm=m$, is 

```latex
\begin{equation*}
L(s)=L(s)b(s,t)\chi\big(\phi(t),\phi(s)\big)^{-1}.
\end{equation*}
```

 Its crossing-through-fusion diagram is 

```latex
\text{[D446]}
 =\text{[D447]}.
```

 [D446](../diagram-index.md#d446); [D447](../diagram-index.md#d447)

 Since $L(s)\ne0$, symmetry gives $b(s,t)=\chi(\phi(s),\phi(t))$ for all $s,t\in S$. The other mixed hexagons give 

```latex
\begin{equation*}
\begin{aligned}
 L(st)&=L(s)L(t)\chi\big(\phi(s),\phi(t)\big)^{-1},\quad
 R(st)&=R(s)R(t)\chi\big(\phi(s),\phi(t)\big).
\end{aligned}
\end{equation*}
```

 Set $s=t=e$ to obtain $L(e)=R(e)=1$, then set $t=e$ to obtain $L(s)=L(\phi(s))$ and $R(s)=R(\phi(s))$. Both local values are $q$, proving [Equation 8B.6](../paper.md#eq-r).

Conversely, for commutative $S$, formula [Equation 8B.6](../paper.md#eq-r) gives natural invertible crossings with the required ambient boundaries. Under the faithful functor $F_\phi$ every hexagon is a local TY hexagon, hence holds in $\mathcal C_S$. For a monoid, $\phi(1)=e$ gives the unit crossing identities.

*End of proof.*


<a id="ex-ising-hexagon"></a>


**Example 8B.9.** (A hexagon coefficient for $\Z/2\Z$) [Source](../source.tex#L5490); [PDF p. 53](../source.pdf#page=53).


Work in $\mathcal C_A$ over $\mathbb C$, with $A=G_2=\{1,g\}$ and $g^2=1$. Let $\chi(g,g)=-1$, $\tau=1/\sqrt2$, $q(g)=-i$ and $\beta=e^{-\pi i/8}$. Resolve the two routes through the unit initial and final channels. Their coefficients are 

```latex
\underbrace{\frac12q(1)+\frac12q(g)}_{\text{recouple, cross, recouple}}
 =\frac{1-i}{2}
 =\underbrace{\beta\,\frac1{\sqrt2}\,\beta}_{\text{cross, recouple, cross}}.
```

 These are the $(1,1)$ entries of [Equation 8B.8](../paper.md#eq-hex-mmm); both intermediate channels contribute.

<a id="ai-statement-134"></a>


**Example 8B.10.** (Crossing a label outside the group ideal) [Source](../source.tex#L5504); [PDF p. 53](../source.pdf#page=53).


Use the datum of [Example 5A.3](../paper.md#ex-proper-group-ideal), with $q(a)=-i$ and $\beta=e^{-\pi i/8}$. Since $\phi(s)=a$, 

```latex
\text{[D448]}=-i\text{[D449]}.
```

 [D448](../diagram-index.md#d448); [D449](../diagram-index.md#d449)

 This crossing is defined in $\mathcal C_S$ even though $m$ has no ambient dual.

<a id="ai-statement-135"></a>


**Example 8B.11.** (The one-channel red crossing) [Source](../source.tex#L5513); [PDF p. 53](../source.pdf#page=53).


Return to the restricted idempotent extension $e^2=e$, $em=me=m$, $m^2=e$. If $\alpha_{m,m,m}=\tau\operatorname{id}_m$, with $\tau^2=1$, then 

```latex
\text{[D450]}=\beta\text{[D451]},
 \qquad \beta^2=\tau.
```

 [D450](../diagram-index.md#d450); [D451](../diagram-index.md#d451)

 Crossings involving $e$ or the global unit have coefficient $1$. The red strand is therefore braided, but its local cup still has source $e$, not the global unit $1$.

The order-three data of [Example 4E.5](../paper.md#ex-z3-recoupling) and the order-four datum [Equation 4E.7](../paper.md#eq-z4) therefore give unbraided categories: their groups contain elements whose square is not the identity.


<a id="section-8c"></a>

### 8C. Braid matrices

<!-- Source: source.tex line 5530; PDF page 54. -->


Next up:


<a id="prop-braid-matrices"></a>


**Proposition 8C.1.** (Three-strand braid matrices) [Source](../source.tex#L5534); [PDF p. 54](../source.pdf#page=54).


In the splitting-tree basis $\{I_a^L:m\to m^3\}_{a\in A}$, let $b_1=c_{m,m}\otimes\operatorname{id}_m$ and $b_2=\operatorname{id}_m\otimes c_{m,m}$. Their matrices are 

```latex
\begin{equation*}
(b_1)_{a,c}=\delta_{a,c}\frac{\beta}{q(a)},\qquad
 b_2=F^{-1}RF,\qquad (b_2)_{a,c}=\frac{\tau}{\beta}q(ac).
\end{equation*}
```

 They satisfy the braid relation.

**Proof.**

The first crossing acts on the left pair and contributes $r(a)$. For the second, apply the local projector reduction [Equation 6B.6](../paper.md#eq-graphical-local-projector) to each crossing channel: 

```latex
(b_2)_{a,c}=\frac\beta N\sum_bq(b)^{-1}\chi(ac,b)
 =\frac\beta N G(q^{-1})q(ac)=\frac\tau\beta q(ac).
```

 For the three-crossing words, resolve their trees. The first has coefficient $r(a)(\tau/\beta)q(ac)r(c)\allowbreak=\tau\beta\chi(a,c)$. The second has coefficient 

```latex
\frac{\tau^2}{\beta}\sum_b\frac{q(ab)q(bc)}{q(b)}
 =\frac{\tau^2}{\beta}q(a)q(c)\frac{G(q)}{q(ac)}
 =\tau\beta\chi(a,c).
```

 Both expansions therefore give 

```latex
\begin{equation*}
\text{[D452]}
 =\sum_{a,c}\tau\beta\chi(a,c)\text{[D453]}
 =\text{[D454]}.
\end{equation*}
```

 [D452](../diagram-index.md#d452); [D453](../diagram-index.md#d453); [D454](../diagram-index.md#d454)

 The proof is complete.

*End of proof.*

[Lemma 6B.3](../paper.md#lem-path-action) and [Lemma 8B.4](../paper.md#lem-gauss) give 

```latex
\begin{align*}
b_{2j-1}|\mathbf a\rangle
 =\frac{\beta}{q(a_{j-1}^{-1}a_j)}|\mathbf a\rangle,
 \quad
 b_{2j}|\mathbf a\rangle
 =\frac{\tau}{\beta}\sum_c q(ca_j)
 |a_1,\ldots,a_{j-1},c,a_{j+1},\ldots\rangle.
\end{align*}
```

 Here every group element has order at most two.

For the order-two examples work over $\mathbb C$ with $A=G_2=\{1,g\}$, $g^2=1$, $\chi(g,g)=-1$, $\tau=1/\sqrt2$, and fix 

```latex
\nu=1,\qquad q(g)=-i,\qquad \beta=e^{-\pi i/8}.
```

 Thus $\delta=\sqrt2$. The four nontrivial crossing types resolve as 

```latex
\begin{equation*}
\begin{gathered}
 \text{[D455]}=-\text{[D456]},\qquad
 \text{[D457]}=-i\text{[D458]},\qquad
 \text{[D459]}=-i\text{[D460]},\\[1ex]
 \text{[D461]}=\beta\bigg(
   \text{[D462]}+i\text{[D463]}\bigg).
\end{gathered}
\end{equation*}
```

 [D455](../diagram-index.md#d455); [D456](../diagram-index.md#d456); [D457](../diagram-index.md#d457); [D458](../diagram-index.md#d458); [D459](../diagram-index.md#d459); [D460](../diagram-index.md#d460); [D461](../diagram-index.md#d461); [D462](../diagram-index.md#d462); [D463](../diagram-index.md#d463)

 The two mixed resolutions are maps between different words; their vertices record the required absorption maps.

<a id="ai-statement-137"></a>


**Example 8C.2.** (Three-strand braid matrices) [Source](../source.tex#L5599); [PDF p. 54](../source.pdf#page=54).


Let $b_i$ be the positive crossing on positions $i,i+1$. In the splitting basis $(I_1^L,I_g^L)$, $b_1=R$ and 

```latex
\begin{equation*}
R=\begin{pmatrix}e^{-\pi i/8}&0\\0&e^{3\pi i/8}\end{pmatrix},\qquad
 b_2=\frac{e^{-\pi i/8}}2
 \begin{pmatrix}1+i&1-i\\1-i&1+i\end{pmatrix}.
\end{equation*}
```

 For instance, $b_2I_1^L=\frac{e^{-\pi i/8}}2((1+i)I_1^L+(1-i)I_g^L)$.


<a id="lem-z2-skein"></a>


**Lemma 8C.3.** (A skein calculation) [Source](../source.tex#L5611); [PDF p. 55](../source.pdf#page=55).


The positive and negative $m$-crossings have the cup--cap expansions 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D464]}
 =\beta\left(i\text{[D465]}+\frac{1-i}{\sqrt2}\text{[D466]}\right),\quad
 \text{[D467]}
 =\beta^{-1}\left(-i\text{[D468]}+\frac{1+i}{\sqrt2}\text{[D469]}\right).
\end{aligned}
\end{equation*}
```

 [D464](../diagram-index.md#d464); [D465](../diagram-index.md#d465); [D466](../diagram-index.md#d466); [D467](../diagram-index.md#d467); [D468](../diagram-index.md#d468); [D469](../diagram-index.md#d469)

 The two crossings cancel: 

```latex
\begin{equation*}
\text{[D470]}=\text{[D471]}.
\end{equation*}
```

 [D470](../diagram-index.md#d470); [D471](../diagram-index.md#d471)


**Proof.**

Substitute $e_1=U/\sqrt2$ and $e_{g}=1-U/\sqrt2$ into $c_{m,m}=\beta(e_1+ie_{g})$ and $c_{m,m}^{-1}=\beta^{-1}(e_1-ie_{g})$. Multiplying the two expressions, the coefficient of $1$ is $1$ and the coefficient of $U$, after using $U^2=\sqrt2U$, is $\frac{i(1+i)-i(1-i)}{\sqrt2}
 +\frac{(1-i)(1+i)}2\sqrt2=0$.

*End of proof.*


<a id="ex-z2-braid-square"></a>


**Example 8C.4.** (Two crossings change a channel) [Source](../source.tex#L5638); [PDF p. 55](../source.pdf#page=55).


Let $b_i$ be the positive crossing on positions $i,i+1$. Since the square of its $g$-channel scalar is $-\beta^2$, 

```latex
\begin{equation*}
\text{[D472]}
 =\beta^2\bigg(\text{[D473]}-\text{[D474]}\bigg),
 \qquad b_i^2=\beta^2s_i.
\end{equation*}
```

 [D472](../diagram-index.md#d472); [D473](../diagram-index.md#d473); [D474](../diagram-index.md#d474)

 On three strands, $s_2$ exchanges the two left-comb channels. Thus 

```latex
\begin{equation*}
\text{[D475]}=\beta^2\text{[D476]},\qquad
 \text{[D477]}=\beta^2\text{[D478]}.
\end{equation*}
```

 [D475](../diagram-index.md#d475); [D476](../diagram-index.md#d476); [D477](../diagram-index.md#d477); [D478](../diagram-index.md#d478)

 A further pair returns to the original channel, with scalar $\beta^4=-i$.


<a id="section-8d"></a>

### 8D. Balancing and ribbon twists

<!-- Source: source.tex line 5656; PDF page 55. -->


The twist on a tensor product must agree with twisting its factors and then crossing them twice. A *semigroupal balancing* is a natural automorphism $\theta$ of $\mathrm{Id}_{\mathcal C_S}$ satisfying


<a id="eq-balance"></a>


```latex
\begin{equation}
\theta_{X\otimes Y}
 =c_{Y,X}c_{X,Y}(\theta_X\otimes\theta_Y).
\end{equation}
```

 For a monoid require $\theta_1=\operatorname{id}_1$. Balancing also forces $\theta_e=\operatorname{id}_e$ without a global unit. Draw a positive full twist as a $\theta$-coupon. On a simple channel $u\subset r\otimes s$, naturality and [Equation 8D.1](../paper.md#eq-balance) give 

```latex
\begin{equation*}
\text{[D479]}
 =
\text{[D480]}.
\end{equation*}
```

 [D479](../diagram-index.md#d479); [D480](../diagram-index.md#d480)

 Its scalar form is $\theta_u=\theta_r\theta_sR_{r,s}^uR_{s,r}^u$.


<a id="prop-twists"></a>


**Proposition 8D.2.** (Balancing and ribbon structures) [Source](../source.tex#L5677); [PDF p. 55](../source.pdf#page=55).


For $N>1$, each ambient braiding $(q,\beta)$ admits exactly two balancing twists: 

```latex
\begin{equation*}
\theta_s=\chi\big(\phi(s),\phi(s)\big)\operatorname{id}_s\quad(s\in S),\qquad
 \theta_m=\rho\beta^{-1}\operatorname{id}_m,\qquad\rho^2=1.
\end{equation*}
```

 Their restrictions to $\mathcal C_A$ are ribbon and induce the local pivotal structures [Equation 7D.2](../paper.md#eq-pivotal). If $S$ is a monoid, $\mathcal C_S$ is ribbon exactly when $S=A$. For nonunital $S$, the ribbon assertion concerns only $\mathcal C_A$. Over $\mathbb C$, the local pivotal choice with positive dimensions has


<a id="eq-canonical-twist"></a>


```latex
\begin{equation}
\theta_m^{\mathrm{can}}=\nu\beta^{-1}\operatorname{id}_m.
\end{equation}
```


**Proof.**

On $s\otimes m=m$, balancing forces $\theta_m=\theta_s\theta_mq(\phi(s))^2$, hence $\theta_s=\chi(\phi(s),\phi(s))$. In particular $\theta_e=1$. The $e$-channel of $mm$ gives $1=\theta_m^2\beta^2$. Conversely the diagonal bicharacter is multiplicative on $S$: its extra factor is $\chi(\phi(s),\phi(t))^2=1$. The black double crossing is $1$, absorption obeys the displayed equation, and every red-red channel satisfies 

```latex
\theta_m^2r(a)^2=q(a)^{-2}=\chi(a,a)=\theta_a.
```

 Thus all balancing equations hold; $\phi(1)=e$ gives the global-unit condition when needed.

Every simple of $\mathcal C_A$ is self-dual. Its duality is $k$-linear, so $(\lambda\operatorname{id}_X)^*=\lambda\operatorname{id}_{X^*}$ and $\theta_{X^*}=(\theta_X)^*$. These restrictions are ribbon. [Proposition 7A.1](../paper.md#prop-ambient-duals) gives the ambient rigidity obstruction.

Using the notation of [Section 7](../paper.md#sec-duality), we identify the pivotal structure via the Drinfeld map 

```latex
u_X=(\operatorname{ev}_X\otimes\operatorname{id}_{X^{**}})
 (c_{X,X^*}\otimes\operatorname{id}_{X^{**}})
 \alpha^{-1}_{X,X^*,X^{**}}
 (\operatorname{id}_X\otimes\operatorname{coev}_{X^*}).
```

 The cup and cap select the unit channel, giving 

```latex
\begin{equation*}
u_m=\tau^{-1}r(1)(F^{-1})_{1,1}\operatorname{id}_m=\beta\operatorname{id}_m.
\end{equation*}
```

 For $a$, we obtain $u_a=\chi(a,a)\operatorname{id}_a$. Since $j_X=u_X\theta_X$, this gives $j_a=1,j_m=\rho$. The canonical choice follows from [Proposition 7D.1](../paper.md#prop-pivotal).

*End of proof.*

The twist relations are 

```latex
\begin{equation*}
\text{[D481]}=\chi\big(\phi(s),\phi(s)\big)\text{[D482]},\qquad
 \text{[D483]}=\rho\beta^{-1}\text{[D484]}.
\end{equation*}
```

 [D481](../diagram-index.md#d481); [D482](../diagram-index.md#d482); [D483](../diagram-index.md#d483); [D484](../diagram-index.md#d484)

 The Drinfeld map in $\mathcal C_A$ has output $m^{**}=m$: 

```latex
\begin{equation*}
\text{[D485]}
 =\beta\text{[D486]}.
\end{equation*}
```

 [D485](../diagram-index.md#d485); [D486](../diagram-index.md#d486)

 Closing the second strand of a red crossing gives the twist:


<a id="lem-positive-curl"></a>


**Lemma 8D.4.** (Positive curl) [Source](../source.tex#L5743); [PDF p. 56](../source.pdf#page=56).


For either local pivotal choice, the partial closure lies in $\operatorname{End}_{\mathcal C_S}(m)$ and satisfies 

```latex
\begin{equation*}
\operatorname{ptr}_{2,j}(c_{m,m})=\theta_m
 =\rho\beta^{-1}\operatorname{id}_m.
\end{equation*}
```


**Proof.**

Resolve the crossing and apply [Lemma 7F.1](../paper.md#lem-channel-trace): 

```latex
\operatorname{ptr}_{2,j}(c_{m,m})
 =\frac{\beta}{d_m}\sum_a q(a)^{-1}\operatorname{id}_m
 =\rho\tau\beta\frac{N}{G(q)}\operatorname{id}_m
 =\rho\beta^{-1}\operatorname{id}_m.
```

 We used $G(q)G(q^{-1})=N$, $\beta^2=\tau G(q)$ and $\tau^2N=1$. The diagram, with top cap $\operatorname{ev}_{m^*}$ preceded by $j_m$, is


<a id="eq-positive-curl-picture"></a>


```latex
\begin{equation}
\begin{aligned}
 \text{[D487]}
 &=\sum_a\frac\beta{q(a)}\,\text{[D488]}\\[1ex]
 &=\frac\beta{d_m}G(q^{-1})\text{[D489]}
 =\rho\beta^{-1}\text{[D490]}=\text{[D491]}.
\end{aligned}
\end{equation}
```

 [D487](../diagram-index.md#d487); [D488](../diagram-index.md#d488); [D489](../diagram-index.md#d489); [D490](../diagram-index.md#d490); [D491](../diagram-index.md#d491)

 The proof is complete.

*End of proof.*

Over $\mathbb C$, for $A=G_2=\{1,g\}$, $g^2=1$, and $\tau=\nu/\sqrt2$, the braidings are specified by 

```latex
q(g)\in\{i,-i\},\qquad \beta^2=\tau(1+q(g)).
```

 For either choice of $\beta$, the crossing and canonical twist on two $m$-strands and on a simple strand are 

```latex
\begin{equation*}
c_{m,m}=\beta(e_1+q(g)^{-1}e_g),\qquad
 \theta_g=-1,\qquad\theta_m=\nu\beta^{-1}.
\end{equation*}
```

 The choices of $\nu$ and $q(g)$ give the following canonical twists. Each row also has the simultaneous sign change of $\beta$ and $\theta_m^{\mathrm{can}}$.

| $\nu$ | $q(g)$ | one choice of $\beta$ | $\theta_m^{\mathrm{can}}$ |
| --- | --- | --- | --- |
| $1$ | $-i$ | $e^{-\pi i/8}$ | $e^{\pi i/8}$ |
| $1$ | $i$ | $e^{\pi i/8}$ | $e^{-\pi i/8}$ |
| $-1$ | $-i$ | $e^{3\pi i/8}$ | $e^{5\pi i/8}$ |
| $-1$ | $i$ | $e^{5\pi i/8}$ | $e^{3\pi i/8}$ |

Changing the pivotal structure reverses both $d_m$ and $\theta_m$. Changing $\beta$, on the other hand, changes the braiding.

For the choice $\nu=\rho=1$, $q(g)=-i$ and $\beta=e^{-\pi i/8}$ used above, the twists are 

```latex
\text{[D492]}=-\text{[D493]},\qquad
 \text{[D494]}=\beta^{-1}\text{[D495]}.
```

 [D492](../diagram-index.md#d492); [D493](../diagram-index.md#d493); [D494](../diagram-index.md#d494); [D495](../diagram-index.md#d495)


<a id="ex-z2-full-twist"></a>


**Example 8D.6.** (The three-strand full twist) [Source](../source.tex#L5809); [PDF p. 57](../source.pdf#page=57).


Put $h=(1+i)/2$ and $k=(1-i)/2$, so that $b_i=\beta(h+ks_i)$. Using $s_1s_2=-s_2s_1$ gives 

```latex
\beta^{-3}b_1b_2b_1
 =h(h^2+k^2)+2h^2k\,s_1+k(h^2-k^2)s_2.
```

 Now $h^2+k^2=0$ and $2h^2k=k(h^2-k^2)=h$. Interchanging $s_1$ and $s_2$ therefore gives


<a id="eq-z2-braid-triple"></a>


```latex
\begin{equation}
b_1b_2b_1=\frac{(1+i)\beta^3}{2}(s_1+s_2)
          =b_2b_1b_2.
\end{equation}
```

 Since $(s_1+s_2)^2=2$, squaring [Equation 8D.7](../paper.md#eq-z2-braid-triple) gives $i\beta^6=\beta^2$, because $\beta^4=-i$. Diagrammatically, 

```latex
\begin{equation*}
\text{[D496]}=\beta^2\text{[D497]}.
\end{equation*}
```

 [D496](../diagram-index.md#d496); [D497](../diagram-index.md#d497)

 Balancing gives the same answer: every summand of $m^3$ is $m$, so the full twist acts by $\theta_m/\theta_m^3=\beta^2$, with the denominator accounting for the three individual ribbon twists.

<a id="ai-statement-143"></a>


**Example 8D.8.** (The one-channel case) [Source](../source.tex#L5833); [PDF p. 57](../source.pdf#page=57).


For $A=\{e\}$, a braiding still requires $S$ commutative. The hexagons give $b(s,t)=L(s)=R(s)=1$, $q(e)=1$, $\beta^2=\tau$, $\tau^2=1$ and $\theta_m=\rho\beta^{-1}$ with $\rho^2=1$. There are two choices of $\beta$ and of $\rho$ outside characteristic $2$; in characteristic $2$, $\tau=\beta=\rho=1$. For $E_2=\{1,e\}$ with $e^2=e$ and $mm=e$, the category is braided and balanced; its red cup has source $e$, so it is not ribbon.

<a id="ai-statement-144"></a>


**Example 8D.9.** (The trivial group) [Source](../source.tex#L5843); [PDF p. 57](../source.pdf#page=57).


Work over $\mathbb C$ and take $S=A=\{1\}$. Then $m^2=1$ and $m$ is invertible. Here $\tau=\nu=\pm1$, $F=(\tau)$, $q(1)=1$ and $\beta^2=\tau$. The canonical twist is $\theta_m=\tau\beta^{-1}=\beta$. Thus $\tau=1$ gives $\beta=\pm1$, whereas $\tau=-1$ gives $\beta=\pm i$. The latter choices have $c_{m,m}^2=-1$. In particular, the factor $\nu$ in [Equation 8D.3](../paper.md#eq-canonical-twist) is necessary even in this case.


<a id="section-8e"></a>

### 8E. Local Hopf links

<!-- Source: source.tex line 5853; PDF page 58. -->


Closing a double crossing gives a Hopf link. We evaluate it with the local trace $\operatorname{Tr}_j^A$. The double crossings, also called monodromies, resolve as


<a id="eq-monodromy-pictures"></a>


```latex
\begin{equation}
\text{[D498]}=\text{[D499]}\,\text{[D500]},\qquad
 \text{[D501]}=\chi(a,a)\text{[D502]}\,\text{[D503]},\qquad
 \text{[D504]}=\beta^2\sum_a\chi(a,a)\text{[D505]}.
\end{equation}
```

 [D498](../diagram-index.md#d498); [D499](../diagram-index.md#d499); [D500](../diagram-index.md#d500); [D501](../diagram-index.md#d501); [D502](../diagram-index.md#d502); [D503](../diagram-index.md#d503); [D504](../diagram-index.md#d504); [D505](../diagram-index.md#d505)


An object is *transparent* if its double crossing with every object is the identity.


<a id="prop-hopf"></a>


**Proposition 8E.2.** [Source](../source.tex#L5867); [PDF p. 58](../source.pdf#page=58).


Choose $\rho^2=1$ and let $S_{X,Y}=\operatorname{tr}(c_{Y,X}c_{X,Y})$, the unnormalized Hopf link value. Then 

```latex
\begin{equation*}
S_{a,b}=1,\qquad S_{a,m}=S_{m,a}=d_m\chi(a,a),\qquad
 S_{m,m}=\beta^2\sum_{a\in A}\chi(a,a).
\end{equation*}
```

 The last sum is $N$ if $\chi$ is alternating, and is $0$ otherwise. An invertible label $a$ is transparent precisely when $\chi(a,a)=1$.

**Proof.**

Close the three relations [Equation 8E.1](../paper.md#eq-monodromy-pictures). The trace of each $e_a$ is $1$, whereas the trace of $\operatorname{id}_{am}$ is $d_m$. The character $a\mapsto\chi(a,a)$ sums to $N$ if trivial and to zero otherwise. An invertible object has trivial monodromy with all invertibles. Its transparency is therefore determined by monodromy with $m$, as in the middle relation of [Equation 8E.1](../paper.md#eq-monodromy-pictures).

*End of proof.*

Writing $D_{X,Y}=c_{Y,X}c_{X,Y}$, the closure is 

```latex
\begin{equation*}
\text{[D506]}
 =S_{X,Y}.
\end{equation*}
```

 [D506](../diagram-index.md#d506)

 The return strands are duals; the coupons are $j_X,j_Y$.

For $A=G_2=\{1,g\}$ with $\tau=1/\sqrt2$, take $\rho=1$.

<a id="ai-statement-146"></a>


**Example 8E.3.** (The Hopf link matrix) [Source](../source.tex#L5896); [PDF p. 58](../source.pdf#page=58).


The Hopf values in the order $(1,g,m)$ are 

```latex
\begin{equation*}
S=\begin{pmatrix}1&1&\sqrt2\\1&1&-\sqrt2\\\sqrt2&-\sqrt2&0\end{pmatrix}.
\end{equation*}
```

 The monodromy of $g$ with $m$ is $-\operatorname{id}_m$, excluding both from the transparent simples. Thus the category is nondegenerate; also $\det S=-8$.


<a id="section-8f"></a>

### 8F. Local two-strand braid closures

<!-- Source: source.tex line 5906; PDF page 58. -->


Let $H_k$ be the scalar obtained by closing $c_{m,m}^k$ with pivotal bends. For $k>0$, it closes the positive two-strand braid with the framing shown: 

```latex
\begin{equation*}
H_1=\text{[D507]},\qquad
 H_2=\text{[D508]},\qquad
 H_3=\text{[D509]}.
\end{equation*}
```

 [D507](../diagram-index.md#d507); [D508](../diagram-index.md#d508); [D509](../diagram-index.md#d509)


<a id="prop-torus"></a>


**Proposition 8F.1.** [Source](../source.tex#L5916); [PDF p. 59](../source.pdf#page=59).


For every integer $k$,


<a id="eq-torus-values"></a>


```latex
\begin{equation}
H_k=\beta^k\sum_a q(a)^{-k}
 =\beta^k
 \begin{cases}
 N,&k\equiv0\pmod4,\\
 G(q^{-1}),&k\equiv1\pmod4,\\
 \sum_a\chi(a,a),&k\equiv2\pmod4,\\
 G(q),&k\equiv3\pmod4.
 \end{cases}
\end{equation}
```

 For either local ribbon structure, $H_1=d_m\theta_m$. The zero-framed positive trefoil, coloured by $m$, has value 

```latex
\begin{equation*}
\theta_m^{-3}H_3=d_m\,\beta^8.
\end{equation*}
```

 These are unnormalized values: the zero-framed unknot has value $d_m$. Over $\mathbb C$, the canonical choice gives $d_m=\sqrt N$.

**Proof.**

By orthogonality, $c_{m,m}^k=\sum_a(\beta/q(a))^k e_a$, including negative $k$. Taking the trace uses $\operatorname{tr}(e_a)=1$; the four cases then follow from $q(a)^4=1$. The identities $G(q^{-1})=N/G(q)$ and $\beta^2=\tau G(q)$ give $H_1=\tau N/\beta=\tau^{-1}/\beta=d_m\theta_m$. The three-crossing closure is a trefoil with framing $3$. Multiplication by $\theta_m^{-3}$ removes the framing: 

```latex
\theta_m^{-3}H_3
 =\rho\beta^3\,\beta^3G(q)
 =\frac{\rho}{\tau}\beta^8=d_m\,\beta^8.
```

 The proof is complete.

*End of proof.*

For even $k$, the two components have no self-crossings, so no framing correction is needed: $H_2$ is the zero-framed Hopf value, and $H_4=N\beta^4$ is the value at linking number $2$.


<a id="ex-unknot-reduction"></a>


**Example 8F.3.** (From a crossing to the zero-framed unknot) [Source](../source.tex#L5956); [PDF p. 59](../source.pdf#page=59).


Work over $\mathbb C$. For the Ising choice in [Example 8B.9](../paper.md#ex-ising-hexagon), use the canonical pivotal structure $\rho=1$. Close a single positive crossing and resolve its two channels: 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D510]}
 &=\beta\left(\text{[D511]}+i\text{[D512]}\right)\\[1ex]
 &=\beta(1+i)=\sqrt2e^{\pi i/8}.
\end{aligned}
\end{equation*}
```

 [D510](../diagram-index.md#d510); [D511](../diagram-index.md#d511); [D512](../diagram-index.md#d512)

 This local ribbon closure is an unknot with framing $+1$. Remove that framing by the inverse twist scalar: 

```latex
e^{-\pi i/8}\text{[D513]}=\sqrt2=\text{[D514]}.
```

 [D513](../diagram-index.md#d513); [D514](../diagram-index.md#d514)

 The zero-framed unknot has value $d_m=\sqrt2$, or $1$ after division by $d_m$.

For the order-two datum $q(g)=-i$, $\beta=e^{-\pi i/8}$, take $\rho=1$. The pivotal coupons are then identities.


<a id="lem-z2-closure"></a>


**Lemma 8F.4.** [Source](../source.tex#L5980); [PDF p. 59](../source.pdf#page=59).


For every integer $r$, 

```latex
\begin{equation*}
H_r=\beta^r(1+i^r).
\end{equation*}
```


**Proof.**

Orthogonality gives $c_{m,m}^r=\beta^r(e_1+i^re_g)$, also for negative $r$, since both eigenvalues are nonzero. Each channel has trace $1$.

*End of proof.*


<a id="ex-ising-trefoil"></a>


**Example 8F.5.** (Hopf and trefoil closures) [Source](../source.tex#L5993); [PDF p. 59](../source.pdf#page=59).


For two crossings, the two channels cancel: 

```latex
\begin{equation*}
\text{[D515]}
 =\beta^2\left(\text{[D516]}-\text{[D517]}\right)
 =\beta^2(1-1)=0.
\end{equation*}
```

 [D515](../diagram-index.md#d515); [D516](../diagram-index.md#d516); [D517](../diagram-index.md#d517)

 This is the Hopf link with both components labelled $m$. The one- and three-crossing closures give 

```latex
\begin{equation*}
\text{[D518]}=\sqrt2\,e^{\pi i/8},\qquad
 \text{[D519]}=\sqrt2\,e^{-5\pi i/8}.
\end{equation*}
```

 [D518](../diagram-index.md#d518); [D519](../diagram-index.md#d519)

 The first is a framing-$1$ unknot, with value $\theta_m d_m=\sqrt2e^{\pi i/8}$. The second is a framing-$3$ trefoil; removing the framing gives 

```latex
\begin{equation*}
\theta_m^{-3}\text{[D520]}
 =e^{-3\pi i/8}\sqrt2e^{-5\pi i/8}=-\sqrt2.
\end{equation*}
```

 [D520](../diagram-index.md#d520)

 Dividing by the unknot value gives $-1$.

Four crossings give two components with linking number $2$ and zero self-framing. The two channels add: 

```latex
\begin{equation*}
\text{[D521]}
 =\beta^4\left(\text{[D522]}+\text{[D523]}\right)
 =-2i.
\end{equation*}
```

 [D521](../diagram-index.md#d521); [D522](../diagram-index.md#d522); [D523](../diagram-index.md#d523)

 More generally, the two channels cancel whenever $r\equiv2\pmod4$. Since $\beta^8=-1$ and $i^8=1$, the framed closure values satisfy 

```latex
H_{4k+2}=0,\qquad H_{r+8}=-H_r,\qquad H_{r+16}=H_r
 \qquad(k,r\in\mathbb Z),
```

 as one easily checks.


<a id="section-8g"></a>

### 8G. Quadratic refinements in coordinates

<!-- Source: source.tex line 6031; PDF page 60. -->


Here $k=\mathbb C$. Let $A=(\mathbb Z/2\mathbb Z)^n$ and let $B$ be an invertible symmetric binary matrix with $\chi(x,y)=(-1)^{x^{\mathsf T}By}$. The following formula lists every quadratic refinement. Binary coordinates are represented by the integers $0,1$.


<a id="lem-binary-q"></a>


**Lemma 8G.1.** [Source](../source.tex#L6039); [PDF p. 60](../source.pdf#page=60).


All refinements of $\chi$ are 

```latex
\begin{equation*}
q_\ell(x)=
 i^{\sum_j B_{jj}x_j}
 (-1)^{\sum_{j<k}B_{jk}x_jx_k+\ell^{\mathsf T}x},
 \qquad\ell\in(\mathbb Z/2\mathbb Z)^n.
\end{equation*}
```

 For each refinement there are two choices of $\beta$ in the fixed normal gauge.

**Proof.**

For a diagonal term use $x_j\mathbin{\oplus}y_j=x_j+y_j-2x_jy_j$ to see that its contribution to $q(x+y)/(q(x)q(y))$ is $(-1)^{B_{jj}x_jy_j}$. An off-diagonal term contributes $(-1)^{B_{jk}(x_jy_k+x_ky_j)}$. Their product is $(-1)^{x^{\mathsf T}By}$, and the $\ell$-term is a character. Thus every displayed function is a refinement. Conversely the ratio of two refinements is a character of $A$, hence has the form $(-1)^{\ell^{\mathsf T}x}$. [Lemma 8B.4](../paper.md#lem-gauss) gives the two square roots for $\beta$.

*End of proof.*

This counts refinements with fixed labels and normal basis. Isometries of $(A,\chi)$ may identify braided equivalence classes.

For $A=(\mathbb Z/2\mathbb Z)^2$, order the labels as $(0,e_1,e_2,e_1+e_2)$.


<a id="ex-v4-alt"></a>


**Example 8G.2.** (Alternating bicharacter) [Source](../source.tex#L6068); [PDF p. 60](../source.pdf#page=60).


Set $\chi(x,y)=(-1)^{x_1y_2+x_2y_1}$. Then 

```latex
\begin{equation*}
F=\frac{\nu}{2}
 \begin{pmatrix}1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1\end{pmatrix}.
\end{equation*}
```

 For $\nu=1$, the refinement $q(x)=(-1)^{x_1x_2}$ has values $(1,1,1,-1)$ and Gauss sum $2$. Choose $\beta=1$. The crossing and canonical twist are 

```latex
c_{m,m}=e_0+e_{e_1}+e_{e_2}-e_{e_1+e_2},\qquad\theta_m=1.
```

 Every double crossing is the identity: the $mm$-channel scalars square to $1$, and $\chi(a,a)=1$ for every $a$. Hence $S_{m,m}=4$.

With the same $\chi$ and $\tau$, instead take $q'(x)=(-1)^{x_1x_2+x_1+x_2}$, with values $(1,-1,-1,-1)$. Now $G(q')=-2$, so we may choose $\beta=i$. Then 

```latex
c_{m,m}=i(e_0-e_{e_1}-e_{e_2}-e_{e_1+e_2}),\qquad
 \theta_m=-i,\qquad c_{m,m}^2=-\operatorname{id}_{mm}.
```

 Now $S_{m,m}=-4$. The invertible objects are transparent and $m$ is not. Thus this planar category admits both symmetric and nonsymmetric braidings.


<a id="ex-v4-dot"></a>


**Example 8G.3.** (Nonalternating bicharacter) [Source](../source.tex#L6095); [PDF p. 61](../source.pdf#page=61).


Set $\chi(x,y)=(-1)^{x_1y_1+x_2y_2}$. Then 

```latex
\begin{equation*}
F=\frac{\nu}{2}
 \begin{pmatrix}1&1&1&1\\1&-1&1&-1\\1&1&-1&-1\\1&-1&-1&1\end{pmatrix}.
\end{equation*}
```

 For $\nu=1$ choose $q(x)=i^{x_1+x_2}$, with values $(1,i,i,-1)$. Its Gauss sum is $2i$, so take $\beta=e^{\pi i/4}$. Thus 

```latex
R=e^{\pi i/4}\operatorname{diag}(1,-i,-i,-1),\qquad
 \theta_m=e^{-\pi i/4},\qquad
 (\theta_0,\theta_{e_1},\theta_{e_2},\theta_{e_1+e_2})=(1,-1,-1,1).
```

 We have $S_{m,m}=0$. The nontrivial invertible $e_1+e_2$ is transparent, so the category is degenerate. The mixed recoupling also differs from [Example 8G.2](../paper.md#ex-v4-alt): $\chi(e_1,e_1)=-1$, whereas $\chi(a,a)=1$ for every $a$ in the alternating case.

The Hopf link distinguishes these three crossing choices, while the trefoil does not. With $\nu=1$, [Equation 8F.2](../paper.md#eq-torus-values) gives:

| $q$ in the order $(0,e_1,e_2,e_1+e_2)$ | $\beta$ | $H_2$ | $H_4$ | zero-framed trefoil |
| --- | --- | --- | --- | --- |
| $(1,1,1,-1)$ | $1$ | $4$ | $4$ | $2$ |
| $(1,-1,-1,-1)$ | $i$ | $-4$ | $4$ | $2$ |
| $(1,i,i,-1)$ | $e^{\pi i/4}$ | $0$ | $-4$ | $2$ |

For example, in the second row $H_3=i^3(1-1-1-1)=2i$ and $\theta_m=-i$, so $\theta_m^{-3}H_3=2$. In the last row, $H_4=(e^{\pi i/4})^4\sum_a1=-4$. Since $\beta^8=1$ in all three rows, the trefoil value is $2$ throughout.


