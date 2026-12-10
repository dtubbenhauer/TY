# 6. Endomorphism algebras

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-6"></a>

## 6. Endomorphism algebras

<!-- Source: source.tex line 3811; PDF page 33. -->


<a id="sec-channels"></a>


We now describe the endomorphism algebras more explicitly. In the ordinary TY case these are closely related to clock--shift, generalized Clifford and twisted tensor-product algebras [[EG23](../paper.md#bib-evga-ty-potts), [GKRZ20](../paper.md#bib-gukirozh-twisted)]. We derive the operators directly from the TY channel projectors in the black/red calculus, uniformly for our semigroup extensions. For related diagrammatic Fourier and para constructions, see [[HPT23](../paper.md#bib-hepete-planar), [JL17](../paper.md#bib-jali-planar-para)].


<a id="section-6a"></a>

### 6A. Channel idempotents and matrix units

<!-- Source: source.tex line 3822; PDF page 33. -->


We focus on powers of $m$. The group identity is $e$ and $N=|A|$ is invertible in $k$. Numerical examples are over $\mathbb C$. When $S=A$, we may write $e$ as $1$.


<a id="thm-ambient-red"></a>


**Lemma 6A.1.** (Reduction to the group ideal) [Source](../source.tex#L3832); [PDF p. 33](../source.pdf#page=33).


For $n\ge1$, the full inclusion $\mathcal C_A\subset\mathcal C_S$ gives 

```latex
B_n:=\operatorname{End}_{\mathcal C_S}(m^n)=\operatorname{End}_{\mathcal C_A}(m^n).
```

 This identification preserves the tree matrix units and all local operators.

**Proof.**

Every positive power of $m$ lies in $\mathcal C_A$. Its channels, associators and tree products are therefore the same in both categories. The presentation below also gives independence of $\tau$.

*End of proof.*

<a id="ai-statement-088"></a>


**Remark 6A.2.** [Source](../source.tex#L3847); [PDF p. 33](../source.pdf#page=33).


The notation $B_n$ refers to powers of $m$; $B_n(S)$ in [Equation 2E.4](../paper.md#eq-semigroup-end) refers to the sum of the black simples.

Resolving two red strands into the channel $a$ and back gives the projector $e_a$. Cancellation makes these projectors orthogonal: 

```latex
\begin{equation*}
\begin{gathered}
 e_a=i_ap_a=\text{[D235]},\qquad
 \text{[D236]}=\delta_{a,b}\text{[D237]},\qquad
 \sum_{a\in A}\text{[D238]}=\text{[D239]}.
\end{gathered}
\end{equation*}
```

 [D235](../diagram-index.md#d235); [D236](../diagram-index.md#d236); [D237](../diagram-index.md#d237); [D238](../diagram-index.md#d238); [D239](../diagram-index.md#d239)


<a id="ai-statement-089"></a>


**Lemma 6A.3.** [Source](../source.tex#L3861); [PDF p. 34](../source.pdf#page=34).


The $e_a$ form a basis of $\operatorname{End}(mm)$ and $\operatorname{End}(mm)\cong k^N$.

**Proof.**

Immediate.

*End of proof.*

On $m^3$ put $L_a=e_a\otimes\operatorname{id}_m$ and $R_b=\operatorname{id}_m\otimes e_b$, and set $M_{a,c}=I_a^LP_c^L$. Their expanded diagrams are 

```latex
M_{a,c}=\text{[D240]}.
```

 [D240](../diagram-index.md#d240)

 The lower tree selects channel $c$ and fuses to $m$; the upper tree splits through channel $a$.


<a id="prop-adjacent"></a>


**Proposition 6A.4.** [Source](../source.tex#L3879); [PDF p. 34](../source.pdf#page=34).


For $a,b,c\in A$,


<a id="eq-adjacent"></a>


```latex
\begin{equation}
L_aR_bL_c=\frac{\chi(ac^{-1},b)}{N}M_{a,c}.
\end{equation}
```

 In particular,


<a id="eq-adjacent-diagonal"></a>


```latex
\begin{equation}
L_aR_bL_a=N^{-1}L_a,\qquad
 M_{a,c}=N L_aR_eL_c.
\end{equation}
```

 Hence $\{L_a,R_b:a,b\in A\}$ generates $\operatorname{End}(m^3)$ and $\operatorname{End}(m^3)\cong\operatorname{Mat}_N(k)$.

**Proof.**

Expanding every channel gives 

```latex
\begin{equation*}
\text{[D241]}
 =\frac{\chi(ac^{-1},b)}{N}\text{[D242]}.
\end{equation*}
```

 [D241](../diagram-index.md#d241); [D242](../diagram-index.md#d242)

 For example, $(L_aR_b)^2=N^{-1}L_aR_b$. Hence $NL_aR_b$ is an idempotent.

Resolve the middle projector into its right splitting and fusion trees. The two remaining overlaps are


<a id="eq-adjacent-overlaps"></a>


```latex
\begin{equation}
\text{[D243]}=\tau\chi(a,b)\text{[D244]},\qquad
 \text{[D245]}=\tau\chi(c,b)^{-1}\text{[D246]}.
\end{equation}
```

 [D243](../diagram-index.md#d243); [D244](../diagram-index.md#d244); [D245](../diagram-index.md#d245); [D246](../diagram-index.md#d246)

 The $F^{-1}$ and $F$ entries multiply to $N^{-1}\chi(ac^{-1},b)$, leaving $M_{a,c}$. Take $c=a$ for the projector sandwich and $b=e$ for all matrix units.

*End of proof.*

<a id="ai-statement-091"></a>


**Example 6A.8.** (Three strands for the group of order two) [Source](../source.tex#L3912); [PDF p. 34](../source.pdf#page=34).


Take $A=G_2=\{1,g\}$, $g^2=1$, $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$.

Write $L_x=e_x\otimes\operatorname{id}_m$, $R_x=\operatorname{id}_m\otimes e_x$ and $M_{x,y}=I_x^LP_y^L$ for $x,y\in\{1,g\}$: 

```latex
M_{1,1}=\text{[D247]},\quad
 M_{g,1}=\text{[D248]},\quad
 M_{1,g}=\text{[D249]},\quad
 M_{g,g}=\text{[D250]}.
```

 [D247](../diagram-index.md#d247); [D248](../diagram-index.md#d248); [D249](../diagram-index.md#d249); [D250](../diagram-index.md#d250)

 In the left-comb basis ordered by $(1,g)$, 

```latex
F=\frac{\nu}{\sqrt2}
 \begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 L_1=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 R_1=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
```


Since $N=2$, the general sandwich relation becomes 

```latex
L_xR_yL_z=\frac12\chi(xz,y)M_{x,z}.
```

 Thus the two middle channels give opposite off-diagonal matrix units: 

```latex
\text{[D251]}
 =\frac12\text{[D252]},\qquad
 \text{[D253]}
 =-\frac12\text{[D254]}.
```

 [D251](../diagram-index.md#d251); [D252](../diagram-index.md#d252); [D253](../diagram-index.md#d253); [D254](../diagram-index.md#d254)

 Indeed, the coefficient is $\tau\chi(x,y)\tau\chi(z,y)=\frac12\chi(xz,y)$.

An off-diagonal tree pair can be nonzero and still have square zero. For $V=2L_gR_1L_1=M_{g,1}$, 

```latex
\begin{equation*}
\text{[D255]}\circ\text{[D256]}=0,\qquad
 \text{[D257]}\circ\text{[D258]}=\text{[D259]}.
\end{equation*}
```

 [D255](../diagram-index.md#d255); [D256](../diagram-index.md#d256); [D257](../diagram-index.md#d257); [D258](../diagram-index.md#d258); [D259](../diagram-index.md#d259)

 Indeed, the middle contraction in the first product is $P_1^LI_g^L=0$; in the second it is $P_g^LI_g^L=\operatorname{id}_m$. More generally, $M_{x,y}M_{z,w}=\delta_{y,z}M_{x,w}$.

<a id="ai-statement-092"></a>


**Example 6A.9.** (Adjacent channels for $\Z/3\Z$) [Source](../source.tex#L3958); [PDF p. 35](../source.pdf#page=35).


For the datum in [Example 4E.5](../paper.md#ex-z3-recoupling), put $e=1$. Then 

```latex
\begin{equation*}
\text{[D260]}=\frac\zeta3\text{[D261]},\qquad
 \text{[D262]}=\frac13\text{[D263]},
\end{equation*}
```

 [D260](../diagram-index.md#d260); [D261](../diagram-index.md#d261); [D262](../diagram-index.md#d262); [D263](../diagram-index.md#d263)

 as one can easily check.


<a id="section-6b"></a>

### 6B. Fusion paths and Fourier operators

<!-- Source: source.tex line 3967; PDF page 35. -->


The successive labels along a splitting comb form a fusion path. For $m^{2r+1}$, the path is determined by $\mathbf a=(a_1,\ldots,a_r)\in A^r$. After the first $2j$ leaves the root is $a_j$; after $2j+1$ leaves it is $m$. Set $a_0=e$. For $m^{2r}$ with fixed root $t$, set $a_r=t$, leaving $a_1,\ldots,a_{r-1}$ free. Denote the splitting map by $|\mathbf a\rangle$. On six leaves this splitting map is 

```latex
\begin{equation*}
|a_1,a_2;t\rangle=\text{[D264]}.
\end{equation*}
```

 [D264](../diagram-index.md#d264)


Write $e_b^{(i)}$ for the $b$-channel projector on strands $i,i+1$, and define the Fourier operator $u_i(x)$ on the same two strands by


<a id="eq-fourier-channels"></a>


```latex
\begin{equation}
\text{[D265]}=e_b,\qquad
 \text{[D266]}
 =\sum_{b\in A}\chi(x,b)\text{[D267]}.
\end{equation}
```

 [D265](../diagram-index.md#d265); [D266](../diagram-index.md#d266); [D267](../diagram-index.md#d267)

 Placing these diagrams on strands $i,i+1$ gives $e_b^{(i)}$ and $u_i(x)$.


<a id="lem-fourier-inversion"></a>


**Lemma 6B.2.** (Fourier inversion) [Source](../source.tex#L3990); [PDF p. 35](../source.pdf#page=35).


For $1\le i<n$, 

```latex
e_b^{(i)}
 =\frac1N\sum_{x\in A}\chi(x,b)^{-1}u_i(x).
```


**Proof.**

This is character orthogonality, [Equation 4E.2](../paper.md#eq-orthogonality).

*End of proof.*


<a id="lem-path-action"></a>


**Lemma 6B.3.** (Local action on paths) [Source](../source.tex#L4002); [PDF p. 36](../source.pdf#page=36).


For all admissible indices, 

```latex
\begin{align*}
e_b^{(2j-1)}|\mathbf a\rangle
 &=\delta_{b,a_{j-1}^{-1}a_j}|\mathbf a\rangle,
 \\
 e_b^{(2j)}|\mathbf a\rangle
 &=\frac1N\sum_{c\in A}\chi(ca_j^{-1},b)
 |a_1,\ldots,a_{j-1},c,a_{j+1},\ldots\rangle.
\end{align*}
```

 Consequently


<a id="eq-path-u-odd"></a>
<a id="eq-path-u-even"></a>


```latex
\begin{align}
u_{2j-1}(x)|\mathbf a\rangle
 &=\chi(x,a_{j-1}^{-1}a_j)|\mathbf a\rangle,
 \\
 u_{2j}(x)|\mathbf a\rangle
 &=|a_1,\ldots,a_{j-1},x^{-1}a_j,a_{j+1},\ldots\rangle.
\end{align}
```


**Proof.**

For an odd position, contract the prefix to $h=a_{j-1}$. Reassociate the local tree by the splitting form of [Equation 5B.3](../paper.md#eq-r-amm): 

```latex
\text{[D268]}
 =\text{[D269]}.
```

 [D268](../diagram-index.md#d268); [D269](../diagram-index.md#d269)

 The pair channel is $h^{-1}a_j$, with coefficient $1$. A $b$-projector therefore gives $\delta_{b,h^{-1}a_j}$, and its Fourier sum acts diagonally: 

```latex
\begin{equation*}
\text{[D270]}
 =\chi(x,h^{-1}a)\text{[D271]}.
\end{equation*}
```

 [D270](../diagram-index.md#d270); [D271](../diagram-index.md#d271)

 For an even position, contract the prefix to $m$. Resolve the right pair, then recouple back:


<a id="eq-graphical-local-projector"></a>


```latex
\begin{equation}
\text{[D272]}
 =\frac1N\sum_c\chi(ca^{-1},b)\text{[D273]}.
\end{equation}
```

 [D272](../diagram-index.md#d272); [D273](../diagram-index.md#d273)

 The coefficient is the product $(F^{-1})_{c,b}F_{b,a}$ from [Equation 6A.7](../paper.md#eq-adjacent-overlaps). Fourier summation forces $xca^{-1}=e$: 

```latex
\begin{equation*}
\text{[D274]}
 =\text{[D275]}.
\end{equation*}
```

 [D274](../diagram-index.md#d274); [D275](../diagram-index.md#d275)

 Reattach the prefix and suffix. For the first pair, $a_0=e$ uses the local comparison $em\cong m$.

*End of proof.*


<a id="ex-local-z3"></a>
<a id="ex-z3-weyl"></a>


**Example 6B.7.** (Fourier operators for $\Z/3\Z$) [Source](../source.tex#L4052); [PDF p. 36](../source.pdf#page=36).


Work over $\mathbb C$. Let $A=\langle g\mid g^3=e\rangle$ and $\chi(g,g)=\zeta=e^{2\pi i/3}$. On three strands, 

```latex
\text{[D276]}
 =\zeta\text{[D277]},\qquad
 \text{[D278]}
 =\text{[D279]}.
```

 [D276](../diagram-index.md#d276); [D277](../diagram-index.md#d277); [D278](../diagram-index.md#d278); [D279](../diagram-index.md#d279)

 Thus the first Fourier operator is diagonal, while the second shifts the channel. (For Fourier transforms, matrix units and Pauli operators, compare [[JL17](../paper.md#bib-jali-planar-para), Sections 6.3--6.5 and 9].) For example, 

```latex
\text{[D280]}
 =\tau^2\text{[D281]}
 =\frac13\text{[D282]},
 \qquad
 \text{[D283]}\circ\text{[D284]}
 =\text{[D285]}
 =\text{[D286]}.
```

 [D280](../diagram-index.md#d280); [D281](../diagram-index.md#d281); [D282](../diagram-index.md#d282); [D283](../diagram-index.md#d283); [D284](../diagram-index.md#d284); [D285](../diagram-index.md#d285); [D286](../diagram-index.md#d286)


In the path basis $\{|e\rangle,|g\rangle,|g^2\rangle\}$, put 

```latex
Z=u_1(g)=
 \begin{pmatrix}1&0&0\\0&\zeta&0\\0&0&\zeta^2\end{pmatrix},
 \qquad
 X=u_2(g^2)=
 \begin{pmatrix}0&0&1\\1&0&0\\0&1&0\end{pmatrix}.
```

 Then $X|a\rangle=|ga\rangle$ and $ZX=\zeta XZ$. Hence the nine operators $X^jZ^k$, $0\le j,k<3$, form a basis of $\operatorname{End}(m^3)$. For instance, 

```latex
L_e=\frac13(1+Z+Z^2),\qquad
 M_{g,e}=XL_e=\frac13(X+XZ+XZ^2).
```

 The commutator reduces diagrammatically to


<a id="eq-z3-commutator"></a>


```latex
\begin{equation}
\text{[D287]}
 =\zeta\,\text{[D288]}
 =\zeta\,\text{[D289]}.
\end{equation}
```

 [D287](../diagram-index.md#d287); [D288](../diagram-index.md#d288); [D289](../diagram-index.md#d289)

 The coupons expand into the channel projectors of [Equation 6B.1](../paper.md#eq-fourier-channels).

Fourier operators also compare the two ways of absorbing a black strand. For $s\in S$, put 

```latex
d_s^L=p_{ms}^{m}\otimes\operatorname{id}_m,\qquad
 d_s^R=\operatorname{id}_m\otimes p_{sm}^{m}:msm\longrightarrow mm
```

 in the strict diagram category. The first absorbs $s$ to the left, the second to the right. Changing between them gives a Fourier operator on $mm$.


<a id="lem-absorption"></a>


**Lemma 6B.9.** (Moving an absorption) [Source](../source.tex#L4110); [PDF p. 37](../source.pdf#page=37).


For every $s\in S$, 

```latex
\begin{equation*}
d_s^L=\left(\sum_{x\in A}\chi(\phi(s),x)^{-1}e_x\right)d_s^R,
 \qquad d_s^L(d_s^R)^{-1}=u_1(\phi(s)^{-1}).
\end{equation*}
```


**Proof.**

The fusion relation [Equation 5B.4](../paper.md#eq-r-mam) gives 

```latex
\text{[D290]}
 =\chi\big(\phi(s),x\big)^{-1}\text{[D291]},
```

 [D290](../diagram-index.md#d290); [D291](../diagram-index.md#d291)

 or $p_xd_s^L=\chi(\phi(s),x)^{-1}p_xd_s^R$. Multiply by $i_x$ and sum. The definition of the Fourier operator gives the second equality.

*End of proof.*

For $s=a\in A$ this is the expanded absorption comparison 

```latex
\begin{equation*}
\text{[D292]}
 =\sum_x\chi(a,x)^{-1}\text{[D293]}.
\end{equation*}
```

 [D292](../diagram-index.md#d292); [D293](../diagram-index.md#d293)


<a id="section-6c"></a>

### 6C. An algebra presentation

<!-- Source: source.tex line 4135; PDF page 37. -->


The Fourier operators give a particularly small diagrammatic presentation. Over $\mathbb C$, its abstract algebra relations and ordered basis are those of [[GKRZ20](../paper.md#bib-gukirozh-twisted), Section 3.1 and Proposition 3.2], with twisting bicharacter $\chi^{-1}$. Here the generators are realized by TY channel operators.


<a id="thm-centralizers"></a>


**Theorem 6C.1.** [Source](../source.tex#L4140); [PDF p. 38](../source.pdf#page=38).


For $n\ge2$, the local operators of [Equation 6B.1](../paper.md#eq-fourier-channels) present $B_n=\operatorname{End}(m^n)$ by the relations


<a id="eq-u-group"></a>
<a id="eq-u-near"></a>
<a id="eq-u-far"></a>


```latex
\begin{align}
\text{[D294]}
 &=\text{[D295]},
 \text{[D296]}
=\text{[D297]},
 
 \\[1ex]
 \text{[D298]}
 &=\chi(x,y)^{-1}
   \text{[D299]},
 
 \\[1ex]
 \text{[D300]}
 &=\text{[D301]}.
\end{align}
```

 [D294](../diagram-index.md#d294); [D295](../diagram-index.md#d295); [D296](../diagram-index.md#d296); [D297](../diagram-index.md#d297); [D298](../diagram-index.md#d298); [D299](../diagram-index.md#d299); [D300](../diagram-index.md#d300); [D301](../diagram-index.md#d301)

 Here $x,y\in A$ and $1\le i,j<n$: the first relations act at one site $i$, the second at sites $i,i+1$ with $i<n-1$, and disjoint sites commute for $|i-j|>1$. Their ordered monomials


<a id="eq-u-basis"></a>


```latex
\begin{equation}
u_1(x_1)u_2(x_2)\cdots u_{n-1}(x_{n-1}),
 \qquad (x_1,\ldots,x_{n-1})\in A^{n-1},
\end{equation}
```

 form a basis. This implies


<a id="eq-centralizer-blocks"></a>


```latex
\begin{equation}
\operatorname{End}(m^{2r+1})\cong\operatorname{Mat}_{N^r}(k),\qquad
 \operatorname{End}(m^{2r})\cong\bigoplus_{t\in A}\operatorname{Mat}_{N^{r-1}}(k).
\end{equation}
```


**Proof.**

Channel orthogonality gives [Equation 6C.2](../paper.md#eq-u-group), while disjoint supports give [Equation 6C.4](../paper.md#eq-u-far). For adjacent supports, one Fourier operator shifts the channel seen by the other. The coefficient changes by $\chi(x,y)^{-1}$, giving [Equation 6C.3](../paper.md#eq-u-near).

The three relations put every word into the ordered form [Equation 6C.5](../paper.md#eq-u-basis), so the presented algebra has dimension at most $N^{n-1}$.

For generation, put 

```latex
v_j(x)=u_1(x)u_3(x)\cdots u_{2j-1}(x).
```

 By [Equation 6B.4](../paper.md#eq-path-u-odd), $v_j(x)$ acts by $\chi(x,a_j)$. Hence 

```latex
\frac1N\sum_x\chi(x,c)^{-1}v_j(x)
```

 projects onto paths with $a_j=c$, while $u_{2j}(x)$ shifts that coordinate by $x^{-1}$. Products of these projections and shifts give all matrix units inside each root block.

For $n=2r$, the operator $v_r(x)$ acts by $\chi(x,t)$ on root $t$, so


<a id="eq-central-root"></a>


```latex
\begin{equation}
z_t=\frac1N\sum_x\chi(x,t)^{-1}v_r(x)
\end{equation}
```

 projects onto that root block. There are $N^r$ paths for odd $n$, and $N^{r-1}$ paths in each of the $N$ even root blocks. Hence [Equation 6C.6](../paper.md#eq-centralizer-blocks) follows, and the total dimension is $N^{n-1}$. The presented algebra therefore has the correct dimension and maps isomorphically onto $\operatorname{End}(m^n)$.

*End of proof.*


<a id="section-6d"></a>

### 6D. Root blocks and simple modules

<!-- Source: source.tex line 4206; PDF page 38. -->


<a id="sec-sandwich"></a>


Fix $n\ge1$ and put $\Lambda_n(t)=\Lambda(m^n;t)$ and $S_n=\{t:\Lambda_n(t)\ne\emptyset\}$. Cutting a tree pair at its simple root $t$ leaves a fusion tree below and a splitting tree above. At the cut we have $\operatorname{End}(t)=k\operatorname{id}_t$: 

```latex
\begin{equation*}
E^t_{\mu,\lambda}=I_\mu\,\operatorname{id}_t\,P_\lambda
 =\text{[D302]}.
\end{equation*}
```

 [D302](../diagram-index.md#d302)

 The shaded fans denote the chosen trees, with root $m$ or $t\in A$. Gluing the middle trees gives the scalar pairing (cf. [Lemma 5C.2](../paper.md#lem-trees)) 

```latex
\begin{equation*}
\operatorname{Hom}(m^n,t)\otimes\operatorname{Hom}(t,m^n)\longrightarrow\operatorname{End}(t),
 \qquad P_\lambda\otimes I_\mu\longmapsto
 P_\lambda I_\mu=\delta_{\lambda,\mu}\operatorname{id}_t.
\end{equation*}
```

 The multiplication acts separately on the lower and upper tree indices. This is the sandwich cellular structure, with one scalar algebra at each root, just as in [Section 2](../paper.md#sec-pointed). The spaces spanned by the upper splitting trees give the simple modules.


<a id="prop-sandwich"></a>


**Proposition 6D.1.** (Sandwich cellular basis) [Source](../source.tex#L4241); [PDF p. 39](../source.pdf#page=39).


The tree pairs form a sandwich cellular basis of $B_n$ in the sense of [[Tub24](../paper.md#bib-tu-sandwich-cellular), Definition~2A.3]. Its sandwich cell datum is 

```latex
\begin{equation*}
\begin{gathered}
 P=S_n\ \text{with the antichain order},\qquad
 T(t)=B(t)=\Lambda_n(t),\\
 H_t=\operatorname{End}(t)\cong k,\qquad B_t=\{\operatorname{id}_t\},\qquad
 C(\mu,\operatorname{id}_t,\lambda)=E^t_{\mu,\lambda}.
\end{gathered}
\end{equation*}
```

 The $J$-cells, defined by mutual reachability under two-sided multiplication, are precisely the root blocks.

**Proof.**

[Theorem 5D.3](../paper.md#thm-presentation) gives the basis. By [Equation 5D.2](../paper.md#eq-matrix-product),


<a id="eq-sandwich-product"></a>


```latex
\begin{equation}
E^t_{\mu,\lambda}E^s_{\nu,\kappa}
 =\begin{cases}
 E^t_{\mu,\kappa},&t=s,\ \lambda=\nu,\\
 0,&\text{otherwise}.
 \end{cases}
\end{equation}
```

 For $f=\sum_{s,\eta,\kappa}f^s_{\eta,\kappa}E^s_{\eta,\kappa}$ this gives 

```latex
fE^t_{\mu,\lambda}=\sum_\eta f^t_{\eta,\mu}E^t_{\eta,\lambda},
 \qquad
 E^t_{\mu,\lambda}f=\sum_\kappa f^t_{\lambda,\kappa}E^t_{\mu,\kappa}.
```

 The left coefficients are independent of $\lambda$, and the right coefficients of $\mu$. There are no higher terms in the antichain order. The cell algebra at $t$ has the $B_n$-bimodule factorization 

```latex
\begin{equation*}
\begin{aligned}
 \operatorname{Hom}(t,m^n)\otimes_{H_t}\operatorname{Hom}(m^n,t)
 &\xrightarrow{\ \sim\ }\operatorname{span}_{k}
       \{E^t_{\mu,\lambda}:\mu,\lambda\in\Lambda_n(t)\},\\
 I_\mu\otimes P_\lambda&\longmapsto I_\mu P_\lambda.
\end{aligned}
\end{equation*}
```

 Both factors are free over $H_t$, with the splitting and fusion bases. This verifies (AC1)--(AC3). The product formula also shows that two basis elements lie in the same $J$-cell exactly when their roots agree.

*End of proof.*

A left cell fixes $(t,\lambda)$ and varies $\mu$: it is a column of splitting trees. A right cell fixes $(t,\mu)$ and varies $\lambda$: it is a row of fusion trees. An $H$-cell is the intersection of a left and a right cell; here it is a single basis element. Choosing a diagonal one gives the idempotent corner 

```latex
\operatorname{End}(t)\xrightarrow{\ \sim\ }
 E^t_{\lambda,\lambda}B_nE^t_{\lambda,\lambda},
 \qquad h\longmapsto I_\lambda hP_\lambda.
```


<a id="ai-statement-099"></a>


**Remark 6D.3.** [Source](../source.tex#L4299); [PDF p. 39](../source.pdf#page=39).


This is also a Graham--Lehrer cellular datum [[GL96](../paper.md#bib-grle-cellular)] for the $k$-linear anti-involution $(E^t_{\mu,\lambda})^\star=E^t_{\lambda,\mu}$. [Equation 6D.2](../paper.md#eq-sandwich-product) gives $(fg)^\star=g^\star f^\star$ and $\star^2=\operatorname{id}$; triangularity follows as above.


<a id="cor-path-simples"></a>


**Proposition 6D.4.** (Simple modules) [Source](../source.tex#L4308); [PDF p. 39](../source.pdf#page=39).


A complete set of pairwise nonisomorphic simple left $B_n$-modules (with action by postcomposition) is 

```latex
\begin{equation*}
L_t=\operatorname{Hom}(t,m^n)=\bigoplus_{\lambda\in\Lambda_n(t)}k I_\lambda
 \qquad(t\in S_n).
\end{equation*}
```

 Their path bases and dimensions are 

```latex
\begin{array}{c|c|c|c}
 n&\text{simple modules}&\text{basis indices}&\text{dimension}\\\hline
 2r+1\ (r\ge0)&L_m\ \text{(one)}&A^r&N^r\\
 2r\ (r\ge1)&L_t,\ t\in A\ \text{($N$ in total)}&A^{r-1}&N^{r-1}
\end{array}
```

 For a monoid, $n=0$ additionally gives $B_0=k$ and the single simple $L_1=k$; otherwise there is no ambient empty power.

**Proof.**

In the root-$t$ block, $E^t_{\mu,\lambda}I_\nu=\delta_{\lambda,\nu}I_\mu$; all other blocks act by zero. Matrix units therefore extract any nonzero coefficient of a vector and send it to any basis vector. Thus $L_t$ is simple. The central primitive idempotents are 

```latex
\begin{equation*}
z_t=\sum_{\lambda\in\Lambda_n(t)}E^t_{\lambda,\lambda},
 \qquad z_s|_{L_t}=\delta_{s,t}\operatorname{id}_{L_t}.
\end{equation*}
```

 For even $n$, these are exactly [Equation 6C.7](../paper.md#eq-central-root); for odd $n$, $z_m=1$. They distinguish the modules, and [Equation 6C.6](../paper.md#eq-centralizer-blocks) proves exhaustion. This is the $H$-reduction of [[Tub24](../paper.md#bib-tu-sandwich-cellular), Theorem~2A.17]: each root has the single simple $H_t$-module $k$. Counting the paths gives the displayed dimensions.

*End of proof.*

The path vector $|\mathbf a\rangle$ in [Lemma 6B.3](../paper.md#lem-path-action) is $I_\lambda\in L_t$. By [Equation 6B.4](../paper.md#eq-path-u-odd) and [Equation 6B.5](../paper.md#eq-path-u-even), odd generators act diagonally (as clocks) and even generators shift $a_j\mapsto x^{-1}a_j$. For even powers, $a_r=t$ stays fixed.

<a id="ai-statement-101"></a>


**Example 6D.5.** (The doubled-up group) [Source](../source.tex#L4347); [PDF p. 40](../source.pdf#page=40).


For the semigroup in [Example 5A.3](../paper.md#ex-proper-group-ideal), $N=2$. The red algebras are 

```latex
\operatorname{End}_{\mathcal C_S}(m^{2r+1})\cong\operatorname{Mat}_{2^r}(\mathbb C),\qquad
 \operatorname{End}_{\mathcal C_S}(m^{2r})\cong
 \operatorname{Mat}_{2^{r-1}}(\mathbb C)\oplus\operatorname{Mat}_{2^{r-1}}(\mathbb C),
```

 where $r\geq 1$.

<a id="ai-statement-102"></a>


**Example 6D.6.** (The order-two monoids) [Source](../source.tex#L4358); [PDF p. 40](../source.pdf#page=40).


For the group $G_2=\{1,g\}$ with $g^2=1$, the red square has two channels, 

```latex
\text{[D303]}\,\text{[D304]}
 =\text{[D305]}+\text{[D306]}.
```

 [D303](../diagram-index.md#d303); [D304](../diagram-index.md#d304); [D305](../diagram-index.md#d305); [D306](../diagram-index.md#d306)

 They are orthogonal idempotents: 

```latex
\text{[D307]}\circ\text{[D308]}
 =\delta_{x,y}\text{[D309]},
 \qquad x,y\in\{1,g\}.
```

 [D307](../diagram-index.md#d307); [D308](../diagram-index.md#d308); [D309](../diagram-index.md#d309)

 Thus $B_2\cong k\oplus k$. In general, $B_{2r+1}\cong\operatorname{Mat}_{2^r}(k),\qquad
 B_{2r}\cong\operatorname{Mat}_{2^{r-1}}(k)\oplus\operatorname{Mat}_{2^{r-1}}(k)$.

For the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$, the group ideal is $A=\{e\}$. There is only one red channel, 

```latex
\text{[D310]}\,\text{[D311]}=\text{[D312]},
```

 [D310](../diagram-index.md#d310); [D311](../diagram-index.md#d311); [D312](../diagram-index.md#d312)

 and hence 

```latex
\text{[D313]}\circ\text{[D314]}
 =\text{[D315]}
 =\operatorname{id}_{m^2}.
```

 [D313](../diagram-index.md#d313); [D314](../diagram-index.md#d314); [D315](../diagram-index.md#d315)

 Therefore $B_2\cong k$. More generally, $B_n\cong k$ for every $n\ge1$.


<a id="section-6e"></a>

### 6E. Four-strand blocks

<!-- Source: source.tex line 4391; PDF page 40. -->


Pairwise fusion on four strands gives 

```latex
m^4\cong\bigoplus_{a,b\in A}ab
       \cong\bigoplus_{t\in A}t^{\oplus N}.
```

 For fixed root $t$, the first pair label $a$ determines the second by $b=a^{-1}t$. The fusion and splitting maps are 

```latex
\begin{equation*}
Q_a^t=p_{a,a^{-1}t}^{t}(p_a\otimes p_{a^{-1}t}),\qquad
 J_a^t=(i_a\otimes i_{a^{-1}t})i_{a,a^{-1}t}^{t}.
\end{equation*}
```

 The maps $Q_a^t$ form a basis of $\operatorname{Hom}(m^4,t)$, with diagrams 

```latex
\begin{equation*}
Q_a^t=\text{[D316]},\qquad J_a^t=\text{[D317]}.
\end{equation*}
```

 [D316](../diagram-index.md#d316); [D317](../diagram-index.md#d317)

 The matrix units $J_b^tQ_a^t$ satisfy


<a id="eq-four-matrix"></a>


```latex
\begin{equation}
(J_b^tQ_a^t)(J_d^uQ_c^u)
 =\delta_{t,u}\delta_{a,d}J_b^tQ_c^t,
 \qquad
 \operatorname{End}(m^4)\cong\bigoplus_{t\in A}\operatorname{Mat}_N(k).
\end{equation}
```


The corresponding pair of trees is 

```latex
\begin{equation*}
J_b^tQ_a^t=\text{[D318]}.
\end{equation*}
```

 [D318](../diagram-index.md#d318)

 The lower tree fuses the pairs through $a$ and $a^{-1}t$ to root $t$; the upper tree splits through $b$ and $b^{-1}t$. Thus $t$ fixes the block, $a$ its column and $b$ its row. Cancelling the middle trees gives [Equation 6E.1](../paper.md#eq-four-matrix). The $N$ splitting trees $J_a^t$ form a basis of $L_t$.

By [Equation 5B.3](../paper.md#eq-r-amm), this pair basis agrees with the comb basis. [Lemma 6B.3](../paper.md#lem-path-action) gives 

```latex
\begin{equation*}
(e_a^{(1)})_{x,y}=\delta_{x,y}\delta_{x,a},\quad
 (e_b^{(2)})_{x,y}=\frac{\chi(xy^{-1},b)}N,\quad
 (e_c^{(3)})_{x,y}=\delta_{x,y}\delta_{c,x^{-1}t}.
\end{equation*}
```

 Multiplication in the total-output-$t$ block gives


<a id="eq-four-sandwich"></a>


```latex
\begin{equation}
z_t e_a^{(1)}e_b^{(2)}e_c^{(3)}
 =\frac{\chi(act^{-1},b)}N J_a^tQ_{tc^{-1}}^t.
\end{equation}
```

 The first and last projections select row $a$ and column $tc^{-1}$; the middle matrix contributes the coefficient. In particular, 

```latex
\begin{equation*}
z_t=\sum_a e_a^{(1)}e_{a^{-1}t}^{(3)},\qquad
 J_a^tQ_d^t=N z_t e_a^{(1)}e_e^{(2)}e_d^{(1)}.
\end{equation*}
```

 For instance, 

```latex
(J_b^tQ_a^t)(J_a^tQ_d^t)=J_b^tQ_d^t,
 \qquad (J_b^tQ_d^t)^2=\delta_{b,d}J_b^tQ_d^t.
```


<a id="ai-statement-103"></a>


**Example 6E.3.** (A root projection for $\Z/3\Z$) [Source](../source.tex#L4450); [PDF p. 41](../source.pdf#page=41).


Use $\chi(g,g)=\zeta=e^{2\pi i/3}$. On four strands put $V=u_1(g)u_3(g)$. It acts by $1,\zeta,\zeta^2$ on the roots $e,g,g^2$, respectively. Thus 

```latex
z_g=\tfrac13(1+\zeta^2V+\zeta V^2)
```

 projects onto root $g$. Its product with $3e_a^{(1)}e_e^{(2)}e_d^{(1)}$ is the matrix unit $J_a^gQ_d^g$ in this $3\times3$ block.

For the order-two Jones/Clifford comparison behind the following path models, see, for example, [[ILZ19](../paper.md#bib-iolezh-jones)].


<a id="ex-ising-four"></a>


**Example 6E.4.** ($\Z/2\Z$ again) [Source](../source.tex#L4466); [PDF p. 41](../source.pdf#page=41).


For $A=G_2=\{1,g\}$ with $g^2=1$, the first block decompositions are 

```latex
\begin{gathered}
 m^3\cong m^{\oplus2},\qquad
 m^4\cong1^{\oplus2}\oplus g^{\oplus2},\qquad
 m^5\cong m^{\oplus4},\\
 \dim\operatorname{End}(m^3)=4,\qquad\dim\operatorname{End}(m^4)=8,\qquad\dim\operatorname{End}(m^5)=16.
\end{gathered}
```

 Put 

```latex
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
```

 With $s_i=u_i(g)$, the $m^3$ path space has $s_1=Z$ and $s_2=X$; hence $ZX=-XZ$ and $Z^2=X^2=1$. On $m^4$ the three generators act as 

```latex
(s_1,s_2,s_3)=
 \begin{cases}(Z,X,Z),&t=1,\\(Z,X,-Z),&t=g.\end{cases}
```

 Thus $s_1s_3$ distinguishes the two root blocks, and their central idempotents are $z_1=\tfrac12(1+s_1s_3)$ and $z_g=\tfrac12(1-s_1s_3)$. In the channel basis, [Equation 6E.2](../paper.md#eq-four-sandwich) gives


<a id="eq-ising-four-product"></a>


```latex
\begin{equation}
\text{[D319]}
 =\frac12\text{[D320]}-\frac12\text{[D321]}.
\end{equation}
```

 [D319](../diagram-index.md#d319); [D320](../diagram-index.md#d320); [D321](../diagram-index.md#d321)

 In root $1$ its matrix is $\tfrac12\left(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right)$; in root $g$ it is $-\tfrac12\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$.


<a id="section-6f"></a>

### 6F. Six-strand blocks

<!-- Source: source.tex line 4501; PDF page 42. -->


Continue with $A=G_2=\{1,g\}$, $g^2=1$, and $s_i=u_i(g)$. Six strands give two free channel labels in each root block. There are four fusion paths to each root $t\in\{1,g\}$. Denote their splitting maps by $I_{x,y}^t=|x,y;t\rangle$, where the first two and first four leaves fuse to $x,y\in\{1,g\}$, respectively: 

```latex
\begin{equation*}
I_{1,1}^t=\text{[D322]},\qquad
 I_{g,1}^t=\text{[D323]},\qquad
 I_{g,g}^t=\text{[D324]}.
\end{equation*}
```

 [D322](../diagram-index.md#d322); [D323](../diagram-index.md#d323); [D324](../diagram-index.md#d324)

 The fourth path is $I_{1,g}^t$. Let $P_{x,y}^t$ be the matching fusion map, so $P_{x,y}^tI_{z,w}^t=\delta_{x,z}\delta_{y,w}\operatorname{id}_t$. The root edge is erased when $t=1$.


<a id="lem-z2-six"></a>


**Lemma 6F.1.** [Source](../source.tex#L4517); [PDF p. 42](../source.pdf#page=42).


In the ordered basis $\{|1,1;t\rangle,|1,g;t\rangle,
|g,1;t\rangle,|g,g;t\rangle\}$, put 

```latex
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 \kappa_t=\chi(g,t).
```

 Then the five local generators act by 

```latex
\begin{equation*}
s_1=Z\otimes1,\quad s_2=X\otimes1,\quad
 s_3=Z\otimes Z,\quad s_4=1\otimes X,\quad
 s_5=\kappa_t(1\otimes Z).
\end{equation*}
```

 In particular, $\operatorname{End}(m^6)\cong\operatorname{Mat}_4(\mathbb C)\oplus\operatorname{Mat}_4(\mathbb C)$.

**Proof.**

[Lemma 6B.3](../paper.md#lem-path-action) gives the diagonal scalars $\chi(g,x)$, $\chi(g,xy)$ and $\chi(g,yt)$ for $s_1,s_3,s_5$. The operators $s_2$ and $s_4$ replace $x$ and $y$ by $gx$ and $gy$, respectively. Four paths to each root give the block decomposition.

*End of proof.*

The even generators change the internal labels and preserve the root: 

```latex
\begin{equation*}
\text{[D325]}=\text{[D326]},\qquad
 \text{[D327]}=\text{[D328]}.
\end{equation*}
```

 [D325](../diagram-index.md#d325); [D326](../diagram-index.md#d326); [D327](../diagram-index.md#d327); [D328](../diagram-index.md#d328)

 Also $s_3I_{g,1}^t=-I_{g,1}^t$, while $s_3I_{g,g}^t=I_{g,g}^t$.


<a id="ex-z2-six-unit"></a>


**Example 6F.2.** (A rank-one map on six strands) [Source](../source.tex#L4547); [PDF p. 42](../source.pdf#page=42).


Consider the three disjoint channel projections 

```latex
\begin{equation*}
D_t=e_1^{(1)}e_1^{(3)}e_t^{(5)}
 =\text{[D329]}
 =I_{1,1}^tP_{1,1}^t.
\end{equation*}
```

 [D329](../diagram-index.md#d329)

 The three channels force $x=1$, $y=1$ and root $t$, respectively. Thus 

```latex
V_t=s_2s_4D_t=I_{g,g}^tP_{1,1}^t,\qquad
 W_t=D_ts_4s_2=I_{1,1}^tP_{g,g}^t.
```

 It follows that 

```latex
\begin{equation*}
V_t^2=0,\qquad W_tV_t=D_t,\qquad
 V_tW_t=I_{g,g}^tP_{g,g}^t.
\end{equation*}
```

 The product $s_1s_3s_5$ acts by $\kappa_t$ on the whole root block. Hence its central projections are $z_1=\tfrac12(1+s_1s_3s_5)$ and $z_g=\tfrac12(1-s_1s_3s_5)$.


