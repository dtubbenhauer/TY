# 2. The black strand calculus

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-2"></a>

## 2. The black strand calculus

<!-- Source: source.tex line 1125; PDF page 4. -->


<a id="sec-pointed"></a>


We first describe the black strands.


<a id="section-2a"></a>

### 2A. Conventions

<!-- Source: source.tex line 1129; PDF page 4. -->


The following are used throughout.

-   The ground field $k$ is algebraically closed, of arbitrary characteristic. Categories and functors are $k$-linear, tensor products are bilinear, and Hom spaces are finite-dimensional. We use "fusion category" also in positive characteristic [[ENO05](../paper.md#bib-etnios-fusion), Section 9]. Semigroups are finite and nonempty.

-   We briefly recall the cohomology used below, see [[Nov01](../paper.md#bib-no-semigroup-cohomology), Section 1] for details. The scalars record reassociation; changing multiplication bases changes them by a coboundary. A $3$-cocycle on a semigroup $S$, with trivial coefficients $k^\times$, is a function $\omega:S^{\times3}\to k^\times$ satisfying the pentagon equation

    

<a id="eq-black-cocycle"></a>


    

```latex
\begin{equation}
\omega(s,t,u)\omega(r,st,u)\omega(r,s,t)
 =\omega(rs,t,u)\omega(r,s,tu).
\end{equation}
```

 For a $2$-cochain $z:S^{\times2}\to k^\times$, its coboundary is

    

<a id="eq-black-gauge"></a>


    

```latex
\begin{equation}
dz(r,s,t)=\frac{z(s,t)z(r,st)}{z(rs,t)z(r,s)},
 \qquad \omega'=\omega\,dz.
\end{equation}
```

 The last equality defines when two cocycles are cohomologous. Their classes form $H^3(S,k^\times)$. For monoids we use normalized cochains and cocycles: their value is $1$ whenever an argument is the identity. Every cohomology class has a normalized representative.

-   We distinguish the product label $rs\in S$ from the two-letter word $r\otimes s$. However, we often write $mm$ instead of $m\otimes m$.

-   Diagrams are read from bottom to top: in $fg=f\circ g$, $f$ sits above $g$. Tensor product places diagrams side by side: 

```latex
\text{[D015]}
```

 [D015](../diagram-index.md#d015)

 With words as objects and juxtaposition as tensor product, the diagram categories are strict.

-   Associators have direction $\alpha_{X,Y,Z}:(X\otimes Y)\otimes Z\to X\otimes(Y\otimes Z)$. Our duality convention follows [[Shi11](../paper.md#bib-shi-ty-indicators), Section 3.1].

-   In the TY sections, $A$ denotes the relevant abelian group and $N=|A|$, viewed as a scalar in $k$ when it occurs in a formula. Unless stated otherwise, $N>1$. Complex examples use the positive square root $\sqrt N$ and write $\nu=\tau\sqrt N\in\{1,-1\}$.


<a id="section-2b"></a>

### 2B. Semigroup-graded vector spaces

<!-- Source: source.tex line 1196; PDF page 5. -->


Fix a semigroup $S$ and a cocycle $\omega$. An $S$-graded vector space is a finite-dimensional vector space $V=\bigoplus_{s\in S}V_s$. Its morphisms preserve the grading, so 

```latex
\operatorname{Hom}_{\operatorname{Vec}_S^\omega}(V,W)=\bigoplus_{s\in S}\operatorname{Hom}_k(V_s,W_s).
```

 The tensor product is the ordinary vector space tensor product, graded by multiplication in $S$: 

```latex
(V\otimes W)_t=\bigoplus_{rs=t}V_r\otimes W_s.
```

 Thus a tensor of vectors of degrees $r,s$ has degree $rs$.

<a id="ai-statement-007"></a>


**Definition 2B.1.** [Source](../source.tex#L1211); [PDF p. 5](../source.pdf#page=5).


The category $\mathcal V=\operatorname{Vec}_S^\omega$ is this category of graded vector spaces, with associator on homogeneous vectors $v\in V_r$, $w\in W_s$ and $z\in Z_t$ given by


<a id="eq-vec-associator"></a>


```latex
\begin{equation}
\alpha_{r,s,t}:(v\otimes w)\otimes z
 \longmapsto\omega(r,s,t)\cdot\big(v\otimes(w\otimes z)\big).
\end{equation}
```

 For a monoid its tensor unit is $k$ in degree $1$, with the usual unit maps. We abbreviate $\operatorname{Vec}_S^1$ to $\operatorname{Vec}_S$.

[Equation 2A.1](../paper.md#eq-black-cocycle) says that reassociating four homogeneous vectors using [Equation 2B.2](../paper.md#eq-vec-associator) in either order gives the same result. For a monoid, the normalization ensures compatibility with the tensor unit. Hence $\operatorname{Vec}_S^\omega$ is semigroupal (monoidal without unit), and monoidal when $S$ is a monoid.

Write $k_s$ for the one-dimensional space concentrated in degree $s$. These are the simples, and 

```latex
k_r\otimes k_s\cong k_{rs},\qquad
 \operatorname{Hom}_{\mathcal V}(k_r,k_s)=\begin{cases}k,&r=s,\\0,&r\ne s.\end{cases}
```

 Every object is a finite direct sum of these lines. Choosing one graded line $k_s$ for each $s\in S$, both $(k_r\otimes k_s)\otimes k_t$ and $k_r\otimes(k_s\otimes k_t)$ are identified with $k_{rst}$. The associator between them is nevertheless multiplication by $\omega(r,s,t)$, which need not be $1$.

<a id="ai-statement-008"></a>


**Remark 2B.3.** [Source](../source.tex#L1240); [PDF p. 5](../source.pdf#page=5).


On the simple objects we may use a skeletal model with $k_r\otimes k_s=k_{rs}$. Its associator still acts by $\omega(r,s,t)$.


<a id="section-2c"></a>

### 2C. Multiplication diagrams

<!-- Source: source.tex line 1244; PDF page 5. -->


We now give a presentation by planar diagrams, which is strict, by construction. A strand carries a label in $S$. The generating morphisms are a straight strand, a merge and a split: 

```latex
\operatorname{id}_s=\text{[D016]},\qquad
 \mu_{r,s}=\text{[D017]}:r\otimes s\to rs,\qquad
 \Delta_{r,s}=\text{[D018]}:rs\to r\otimes s.
```

 [D016](../diagram-index.md#d016); [D017](../diagram-index.md#d017); [D018](../diagram-index.md#d018)

 (The inputs at a merge or split are ordered.)


<a id="def-pointed"></a>


**Definition 2C.1.** [Source](../source.tex#L1256); [PDF p. 6](../source.pdf#page=6).


The black strand category $\mathcal P=\mathcal P(S,\omega)$ has nonempty words in $S$ as objects. Morphisms are $k$-linear combinations of diagrams obtained by composing and tensoring the generators above, modulo progressive planar isotopy (cf. Remark [2C.5](../paper.md#remark-isotopy)) and the local relations


<a id="eq-pointed-inverse"></a>


```latex
\begin{equation}
\text{[D019]}=\text{[D020]},\qquad
 \text{[D021]}=\text{[D022]}\,\text{[D023]},
\end{equation}
```

 [D019](../diagram-index.md#d019); [D020](../diagram-index.md#d020); [D021](../diagram-index.md#d021); [D022](../diagram-index.md#d022); [D023](../diagram-index.md#d023)


<a id="eq-pointed-assoc"></a>
<a id="eq-pointed-assoc-picture"></a>


```latex
\begin{align}
\text{[D024]}
 &=\omega(r,s,t)^{-1}\text{[D025]},
 \\[1ex]
 \text{[D026]}
 &=\omega(r,s,t)\text{[D027]}.
\end{align}
```

 [D024](../diagram-index.md#d024); [D025](../diagram-index.md#d025); [D026](../diagram-index.md#d026); [D027](../diagram-index.md#d027)

 Composition stacks diagrams, and tensor product concatenates words and places diagrams side by side. Thus the category is strict semigroupal. We write $\mathcal P(S)=\mathcal P(S,1)$.

For a monoid $M$, use words in $M\setminus\{1\}$, including the empty word, and erase the global unit label (cf. [Equation 2F.3](../paper.md#eq-pointed-bends)). Set $\mu_{1,s}=\mu_{s,1}=\Delta_{1,s}=\Delta_{s,1}=\operatorname{id}_s$. This gives the strict monoidal version $\mathcal P(M,\omega)$.


<a id="remark-isotopy"></a>


**Remark 2C.5.** [Source](../source.tex#L1283); [PDF p. 6](../source.pdf#page=6).


Here progressive isotopy keeps every strand monotone from bottom to top and preserves the ordered inputs and outputs of every vertex, e.g.: 

```latex
\text{[D028]}=\text{[D029]},\qquad
 \text{[D030]}=\text{[D031]}.
```

 [D028](../diagram-index.md#d028); [D029](../diagram-index.md#d029); [D030](../diagram-index.md#d030); [D031](../diagram-index.md#d031)

 Independent vertices may pass each other in height: 

```latex
\text{[D032]}
.
```

 [D032](../diagram-index.md#d032)

 This is also known as the interchange law.

<a id="ai-statement-011"></a>


**Remark 2C.6.** [Source](../source.tex#L1322); [PDF p. 6](../source.pdf#page=6).


Note that $P(S,\omega)$ is always strict, independent of $\omega$, but not skeletal.

The first relations [Equation 2C.2](../paper.md#eq-pointed-inverse) says that merge and split are inverse maps, and [Equation 2C.3](../paper.md#eq-pointed-assoc) is the fusion relation. We will use the following lemma to swap freely between [Equation 2C.3](../paper.md#eq-pointed-assoc) and [Equation 2C.4](../paper.md#eq-pointed-assoc-picture).

<a id="ai-statement-012"></a>


**Lemma 2C.7.** (Asso and coasso) [Source](../source.tex#L1329); [PDF p. 6](../source.pdf#page=6).


Imposing only [Equation 2C.2](../paper.md#eq-pointed-inverse) and [Equation 2C.3](../paper.md#eq-pointed-assoc) (or only [Equation 2C.2](../paper.md#eq-pointed-inverse) and [Equation 2C.4](../paper.md#eq-pointed-assoc-picture)) gives the same category.

**Proof.**

The splitting relation in [Equation 2C.4](../paper.md#eq-pointed-assoc-picture) follows by inverting the fusion relation using [Equation 2C.2](../paper.md#eq-pointed-inverse). The same works the other way around.

*End of proof.*


<a id="ex-order-two-cocycles"></a>


**Example 2C.8.** ($\Z/2\Z$ and the idempotent monoid) [Source](../source.tex#L1339); [PDF p. 6](../source.pdf#page=6).


There are two monoids of order two: $G_2=\{1,g\}$ with $g^2=1$, and the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$. We will use both repeatedly.

For a normalized cocycle, only its value on three copies of the nonidentity element can be nontrivial. For $G_2$, the cocycle equation gives $\omega(g,g,g)^2=1$, so there are two possibilities when $\operatorname{char}k\neq2$. Writing $\lambda=\omega(g,g,g)$, we get 

```latex
\text{[D033]}
 =
 \lambda\,\text{[D034]}.
```

 [D033](../diagram-index.md#d033); [D034](../diagram-index.md#d034)

 For the idempotent monoid $E_2$, the same equation forces $\omega(e,e,e)=1$. Hence 

```latex
\text{[D035]}
 =
 \text{[D036]},
 \qquad
 \text{[D037]}
 =
 \text{[D038]}.
```

 [D035](../diagram-index.md#d035); [D036](../diagram-index.md#d036); [D037](../diagram-index.md#d037); [D038](../diagram-index.md#d038)

 The second picture is cancellation in $\operatorname{End}(e)$, not a closed loop.

A fusion tree is a composite of merges with one output, called its root. Its internal labels are its channels. Reversing its vertices gives a splitting tree. For four leaves the splitting relations give


<a id="eq-semigroup-pentagon"></a>


```latex
\begin{equation}
\text{[D039]}.
\end{equation}
```

 [D039](../diagram-index.md#d039)

 An arrow labeled by a scalar means that its source tree equals that scalar times its target tree.


<a id="lem-pointed-pentagon"></a>


**Lemma 2C.10.** (Pentagon) [Source](../source.tex#L1378); [PDF p. 7](../source.pdf#page=7).


The diagram in [Equation 2C.9](../paper.md#eq-semigroup-pentagon) commutes.

**Proof.**

Equality of the two route coefficients is exactly [Equation 2A.1](../paper.md#eq-black-cocycle).

*End of proof.*


<a id="section-2d"></a>

### 2D. Equivalence and normal forms

<!-- Source: source.tex line 1387; PDF page 7. -->


We now compare the strict diagram category $\mathcal P$ with $\operatorname{Vec}_S^\omega$.


<a id="lem-pointed-evaluation"></a>


**Lemma 2D.1.** (Evaluation) [Source](../source.tex#L1391); [PDF p. 7](../source.pdf#page=7).


Sending a word $s_1\cdots s_n$ to the left-associated tensor product of the lines $k_{s_1},\ldots,k_{s_n}$, and merges and splits to the standard isomorphisms 

```latex
k_r\otimes k_s\rightleftarrows k_{rs},
```

 defines a semigroupal functor 

```latex
\mathcal E_\omega:\mathcal P(S,\omega)\longrightarrow\operatorname{Vec}_S^\omega.
```

 For a monoid it is monoidal.

**Proof.**

Cancellation is immediate. For three letters, the two trees are related by


<a id="eq-vec-associator-picture"></a>


```latex
\begin{equation}
\alpha_{r,s,t}
 =\omega(r,s,t)\,
 \text{[D040]}\circ
 \text{[D041]}.
\end{equation}
```

 [D040](../diagram-index.md#d040); [D041](../diagram-index.md#d041)

 Writing $P_L,P_R$ for the two fusion trees and $I_L,I_R$ for their inverses, [Equation 2D.2](../paper.md#eq-vec-associator-picture) says 

```latex
P_R\alpha I_L=\omega(r,s,t)\operatorname{id}_{rst}.
```

 After identifying the two bracketings with the same word, we obtain $I_L=\omega I_R$ and $P_L=\omega^{-1}P_R$, exactly the relations [Equation 2C.3](../paper.md#eq-pointed-assoc) and [Equation 2C.4](../paper.md#eq-pointed-assoc-picture). The four-letter compatibility is [Lemma 2C.10](../paper.md#lem-pointed-pentagon). The tensor maps of $\mathcal E_\omega$ are the corresponding reassociations; in the monoid case they also include the unit maps.

*End of proof.*

For a word $w$, let $\pi(w)$ be its ordered product. We choose the left comb $\mu_w:w\to\pi(w)$, which merges the letters from left to right, and write $\Delta_w$ for its inverse. For example, 

```latex
\mu_{s_1s_2s_3s_4}=
\text{[D042]}.
```

 [D042](../diagram-index.md#d042)

 For a monoid put $\pi(\emptyset)=1$ and $\mu_\emptyset=\operatorname{id}_1$.


<a id="lem-pointed-normal"></a>


**Lemma 2D.3.** (Multiplication normal form) [Source](../source.tex#L1454); [PDF p. 8](../source.pdf#page=8).


For all allowed words $u,v$,


<a id="eq-pointed-hom"></a>


```latex
\begin{equation}
\operatorname{Hom}_{\mathcal P}(u,v)=
 \begin{cases}
 k\,\Delta_v\mu_u,&\pi(u)=\pi(v),\\
 0,&\pi(u)\ne\pi(v).
 \end{cases}
\end{equation}
```


**Proof.**

Every vertex preserves the product of the boundary labels, so the Hom space is zero when the two products differ. The tree relations change any fusion tree into the left comb, up to a nonzero scalar; splitting trees give the inverse changes.

The spaces in [Equation 2D.4](../paper.md#eq-pointed-hom) contain the generators and are closed under composition, by cancelling the middle combs, and under tensor product, by changing the grafted tree back to the chosen comb. They therefore contain every diagram. Finally, $\mathcal E_\omega(\Delta_v\mu_u)$ is an isomorphism of graded lines, so the displayed map is nonzero.

*End of proof.*

Let $\operatorname{Add}(\mathcal C)$ denote the category obtained from $\mathcal C$ by adjoining finite direct sums and matrices of morphisms.


<a id="thm-pointed-equivalence"></a>


**Theorem 2D.5.** (Diagrammatic presentation) [Source](../source.tex#L1482); [PDF p. 8](../source.pdf#page=8).


Evaluation induces a semigroupal equivalence


<a id="eq-pointed-equivalence"></a>


```latex
\begin{equation}
\operatorname{Add}\big(\mathcal P(S,\omega)\big)\simeq\operatorname{Vec}_S^\omega,
\end{equation}
```

 which is monoidal for a monoid.

**Proof.**

A direct application of Lemmas [2D.1](../paper.md#lem-pointed-evaluation) and [2D.3](../paper.md#lem-pointed-normal), and the immediate fact that every graded vector space is a finite direct sum of the lines $k_s$.

*End of proof.*

<a id="ai-statement-018"></a>


**Remark 2D.7.** [Source](../source.tex#L1495); [PDF p. 8](../source.pdf#page=8).


The normal form itself is independent of $\omega$. Changing another tree to the left comb may contribute products of $\omega^{\pm1}$, but the Hom spaces and their dimensions do not change.


<a id="section-2e"></a>

### 2E. Endomorphism algebras

<!-- Source: source.tex line 1501; PDF page 8. -->


The normal form and [Equation 2D.6](../paper.md#eq-pointed-equivalence) give the endomorphism algebras almost immediately. Put $X_S=\bigoplus_{s\in S}k_s$, and, for $n\ge1$, define 

```latex
\Omega_n(t)=
 \{\mathbf s=(s_1,\ldots,s_n)\in S^n:s_1\cdots s_n=t\},
 \qquad
 d_n(t)=|\Omega_n(t)|.
```

 Thus $d_n(t)$ counts the summands of $X_S^{\otimes n}$ whose product is $t$. Different tuples are kept separate, even if unit labels erase to the same diagram.

For $\mathbf s\in\Omega_n(t)$, let $P_{\mathbf s}:X_S^{\otimes n}\to k_t$ be projection onto the corresponding summand followed by the chosen comb fusion, and let $I_{\mathbf s}:k_t\to X_S^{\otimes n}$ be the inverse splitting followed by summand inclusion.

For $\mathbf u,\mathbf v\in\Omega_n(t)$, put


<a id="eq-semigroup-matrix-pictures"></a>


```latex
\begin{equation}
E^t_{\mathbf v,\mathbf u}
 =I_{\mathbf v}P_{\mathbf u}
 =\text{[D043]}.
\end{equation}
```

 [D043](../diagram-index.md#d043)

 In [Equation 2E.1](../paper.md#eq-semigroup-matrix-pictures), the lower tree first projects to the summand indexed by $\mathbf u$ and fuses it to $t$; the upper tree then splits $t$ into the summand indexed by $\mathbf v$.


<a id="lem-semigroup-matrix-units"></a>


**Lemma 2E.2.** (Tree matrix units) [Source](../source.tex#L1533); [PDF p. 8](../source.pdf#page=8).


We have 

```latex
E^t_{\mathbf v,\mathbf u}E^q_{\mathbf z,\mathbf w}
 =
 \delta_{t,q}\delta_{\mathbf u,\mathbf z}
 E^t_{\mathbf v,\mathbf w}.
```

 Hence the tree pairs are matrix units.

**Proof.**

Stack the two tree pairs. If the middle roots or tuple labels disagree, the middle projection and inclusion compose to zero. Otherwise the middle combs cancel: 

```latex
P_{\mathbf u}I_{\mathbf z}
 =\delta_{\mathbf u,\mathbf z}\operatorname{id}_t.
```

 The remaining lower tree is $P_{\mathbf w}$ and the upper tree is $I_{\mathbf v}$.

*End of proof.*


<a id="thm-semigroup-cells"></a>


**Theorem 2E.3.** (Block decomposition) [Source](../source.tex#L1555); [PDF p. 9](../source.pdf#page=9).


For every cocycle $\omega$ and $n\ge1$,


<a id="eq-semigroup-end"></a>


```latex
\begin{equation}
B_n(S):=\operatorname{End}(X_S^{\otimes n})
 \cong
 \bigoplus_{t:d_n(t)>0}\operatorname{Mat}_{d_n(t)}(k).
\end{equation}
```

 In particular, the algebra is independent of $\omega$ up to isomorphism.

**Proof.**

Fuse every tuple to its product. This gives 

```latex
X_S^{\otimes n}
 \cong
 \bigoplus_{t\in S} k_t^{\oplus d_n(t)}.
```

 By [Lemma 2E.2](../paper.md#lem-semigroup-matrix-units), the maps $E^t_{\mathbf v,\mathbf u}$ are exactly the matrix units of this decomposition.

*End of proof.*

For every $t$ with $d_n(t)>0$, let


<a id="eq-semigroup-simples"></a>


```latex
\begin{equation}
L_t=\operatorname{Hom}(k_t,X_S^{\otimes n})
 =
 \bigoplus_{\mathbf s\in\Omega_n(t)}k I_{\mathbf s}.
\end{equation}
```


<a id="cor-semigroup-simples"></a>


**Proposition 2E.6.** (Simple modules) [Source](../source.tex#L1585); [PDF p. 9](../source.pdf#page=9).


Then the $L_t$ are the pairwise nonisomorphic simple left $B_n(S)$-modules, and 

```latex
\dim L_t=d_n(t).
```


**Proof.**

The root-$t$ block in [Equation 2E.4](../paper.md#eq-semigroup-end) acts on the column space spanned by the $I_{\mathbf s}$ with $\mathbf s\in\Omega_n(t)$, and all other blocks act by zero.

*End of proof.*

Cutting a tree pair at its root leaves two independently varying tree indices and the scalar algebra $\operatorname{End}(k_t)=k$ at the cut. This is the following sandwich cellular structure.


<a id="prop-semigroup-cellularity"></a>


**Proposition 2E.7.** (Cellularity) [Source](../source.tex#L1601); [PDF p. 9](../source.pdf#page=9).


The tree pairs form a sandwich cellular basis of $B_n(S)$, with roots $t$ satisfying $d_n(t)>0$, index sets $\Omega_n(t)$, and sandwich algebras $H_t=k$.

They are also a cellular basis using $\big(E^t_{\mathbf v,\mathbf u}\big)^\star
 =E^t_{\mathbf u,\mathbf v}$.

**Proof.**

The multiplication rule in [Lemma 2E.2](../paper.md#lem-semigroup-matrix-units) acts independently on the two tree indices, with pairing 

```latex
P_{\mathbf u}I_{\mathbf v}
 =\delta_{\mathbf u,\mathbf v}\operatorname{id}_t.
```

 There are no higher terms, so this is the sandwich cell datum of [[Tub24](../paper.md#bib-tu-sandwich-cellular)]. Swapping the two indices is the usual matrix transpose and gives the cellular anti-involution of [[GL96](../paper.md#bib-grle-cellular)].

*End of proof.*

<a id="ai-statement-023"></a>


**Remark 2E.8.** [Source](../source.tex#L1625); [PDF p. 9](../source.pdf#page=9).


The transpose above is defined in the chosen comb basis. For general $\omega$, it need not be reflection of an arbitrary diagram.

Finally, the block sizes can be read directly from the multiplication table.


<a id="lem-semigroup-count"></a>


**Lemma 2E.9.** (Counting products) [Source](../source.tex#L1633); [PDF p. 9](../source.pdf#page=9).


For $n\ge1$,


<a id="eq-semigroup-count"></a>


```latex
\begin{equation}
d_1(t)=1,\qquad
 d_{n+1}(t)=\sum_{sr=t}d_n(s),\qquad
 \dim B_n(S)=\sum_t d_n(t)^2.
\end{equation}
```


**Proof.**

For the recurrence in [Equation 2E.10](../paper.md#eq-semigroup-count), choose the product $s$ of its first $n$ letters and a final letter $r$ with $sr=t$. The dimension formula follows from [Theorem 2E.3](../paper.md#thm-semigroup-cells).

*End of proof.*

For a monoid one may also put $d_0(t)=\delta_{t,1}$ and $B_0(M)=k$. For a semigroup without identity there is no empty tensor power, although each $B_n(S)$ has its own identity $\operatorname{id}_{X_S^{\otimes n}}$. The same argument works for any finite sum of boundary words.

<a id="ai-statement-025"></a>


**Example 2E.11.** ($\Z/2\Z$ and the idempotent monoid) [Source](../source.tex#L1654); [PDF p. 10](../source.pdf#page=10).


For $S=G_2=\{1,g\}$ with $g^2=1$, exactly half of the words in $G_2^n$ have product $1$ and half have product $g$. Thus 

```latex
B_n(G_2)\cong
 \operatorname{Mat}_{2^{n-1}}(k)\oplus\operatorname{Mat}_{2^{n-1}}(k).
```


For the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$, only the word $(1,\ldots,1)$ has product $1$; every other word has product $e$. Hence 

```latex
B_n(E_2)\cong k\oplus\operatorname{Mat}_{2^n-1}(k),
```

 in contrast to the $\mathbb Z/2\mathbb Z$ case.


<a id="section-2f"></a>

### 2F. Duals and braidings

<!-- Source: source.tex line 1671; PDF page 10. -->


<a id="sec-semigroup-structures"></a>


Duality needs invertible labels. Crossings do not.


<a id="prop-semigroup-structures"></a>


**Proposition 2F.1.** (Units and duals) [Source](../source.tex#L1675); [PDF p. 10](../source.pdf#page=10).


The category $\operatorname{Vec}_S^\omega$ has a tensor unit exactly when $S$ is a monoid. For a monoid $M$, the simple $k_s$ has a left or right dual exactly when $s\in M^\times$. Thus $\operatorname{Vec}_M^\omega$ is rigid exactly when $M$ is a group.

**Proof.**

For a tensor unit $U$, the isomorphism $U\otimes k_s\cong k_s$ gives $\dim U=1$. Thus $U\cong k_e$ for some $e$, and the unit maps force $es=s=se$ for every $s$. Conversely, a normalized cocycle gives the usual unit maps when $M$ is a monoid.

If $k_s$ has a left or right dual, the snake identity makes the evaluation nonzero. Some homogeneous summand of the dual therefore has degree $t$ with $ts=1$ or $st=1$. In a finite monoid a one-sided inverse is two-sided, so $s$ is a unit. Conversely, units have the explicit duals below.

*End of proof.*

For $g\in M^\times$, put $g^*=g^{-1}$ and $\varepsilon_g=\omega(g,g^{-1},g)$. Define


<a id="eq-pointed-duality"></a>


```latex
\begin{equation}
\operatorname{coev}_g=\Delta_{g,g^{-1}},\qquad
 \operatorname{ev}_g=\varepsilon_g^{-1}\mu_{g^{-1},g}.
\end{equation}
```

 Thus


<a id="eq-pointed-bends"></a>


```latex
\begin{equation}
\text{[D044]}
 =\text{[D045]},
 \qquad
 \text{[D046]}
 =\varepsilon_g^{-1}\text{[D047]}.
\end{equation}
```

 [D044](../diagram-index.md#d044); [D045](../diagram-index.md#d045); [D046](../diagram-index.md#d046); [D047](../diagram-index.md#d047)

 The label changes from $g$ to $g^{-1}$ when a strand passes through a bend. (One may add orientations if one wants to record this explicitly.)


<a id="lem-pointed-duality"></a>


**Lemma 2F.4.** (Snake identities) [Source](../source.tex#L1712); [PDF p. 10](../source.pdf#page=10).


The maps [Equation 2F.2](../paper.md#eq-pointed-duality) (the diagrams [Equation 2F.3](../paper.md#eq-pointed-bends)) satisfy 

```latex
\text{[D048]}
=\text{[D049]},
\qquad
\text{[D050]}
=\text{[D051]}.
```

 [D048](../diagram-index.md#d048); [D049](../diagram-index.md#d049); [D050](../diagram-index.md#d050); [D051](../diagram-index.md#d051)

 Hence the full subcategory supported on $M^\times$ is rigid.

**Proof.**

The cocycle equation gives $\omega(g^{-1},g,g^{-1})=\varepsilon_g^{-1}$. The first snake has coefficient $\varepsilon_g^{-1}\omega(g,g^{-1},g)=1$; the second has coefficient $\varepsilon_g^{-1}\omega(g^{-1},g,g^{-1})^{-1}=1$. The same construction for $g^{-1}$ gives the opposite dual.

*End of proof.*

Turning a trivalent vertex upside down need not give our chosen splitting vertex exactly. Put $\kappa(g,h)=
 \frac{\omega(h,h^{-1},g^{-1})}
      {\omega(g,h,(gh)^{-1})}$.


<a id="lem-pointed-mate"></a>


**Lemma 2F.5.** (Turning a merge) [Source](../source.tex#L1755); [PDF p. 10](../source.pdf#page=10).


For units $g,h$, turning the merge $\mu_{g,h}$ upside down gives 

```latex
\text{[D052]}
.
```

 [D052](../diagram-index.md#d052)


**Proof.**

Nest the $h$-cup inside the $g$-cup. Reassociating uses $\alpha_{h,h^{-1},g^{-1}}$ and $\alpha^{-1}_{g,h,(gh)^{-1}}$, whose quotient is $\kappa(g,h)$.

*End of proof.*

We use the star to write the operation displayed in Lemma [2F.5](../paper.md#lem-pointed-mate), which then, in algebra, says $(\mu_{g,h})^*
 =\kappa(g,h)\Delta_{h^{-1},g^{-1}}$.

<a id="ai-statement-029"></a>


**Proposition 2F.6.** (Pivotal structure on the units) [Source](../source.tex#L1816); [PDF p. 11](../source.pdf#page=11).


On the subcategory supported on $M^\times$, the maps 

```latex
j_g=\varepsilon_g^{-1}\operatorname{id}_g:g\longrightarrow g^{**}
```

 define a spherical pivotal structure. Every simple has pivotal dimension $1$.

**Proof.**

The cocycle equation gives 

```latex
\frac{\kappa(g,h)}{\kappa(h^{-1},g^{-1})}
 =\frac{\varepsilon_g\varepsilon_h}{\varepsilon_{gh}},
```

 which is exactly the compatibility of $j$ with tensor products. The left and right dimensions are both $1$; for example, 

```latex
\text{[D053]}
 =\operatorname{ev}_{g^{-1}}(j_g\otimes\operatorname{id}_{g^{-1}})\operatorname{coev}_g=1,
```

 [D053](../diagram-index.md#d053)

 which uses the standard picture to illustrate the trace.

*End of proof.*

<a id="ai-statement-030"></a>


**Remark 2F.7.** [Source](../source.tex#L1840); [PDF p. 11](../source.pdf#page=11).


For $\omega=1$, all bend factors, $\kappa$ and $j$ are $1$. A nonunit label has no categorical trace of this kind.

We now turn to crossings.


<a id="prop-semigroup-braiding"></a>


**Proposition 2F.8.** (Crossings without duals) [Source](../source.tex#L1847); [PDF p. 11](../source.pdf#page=11).


If $\operatorname{Vec}_S^\omega$ has a braiding, then $S$ is commutative. For commutative $S$, its braidings are exactly the functions $b:S^{\times2}\to k^\times$ satisfying


<a id="eq-semigroup-hexagon"></a>


```latex
\begin{equation}
\begin{aligned}
 b(r,st)&=b(r,s)b(r,t)
 \frac{\omega(s,r,t)}
 {\omega(r,s,t)\omega(s,t,r)},\\
 b(rs,t)&=b(r,t)b(s,t)
 \frac{\omega(r,s,t)\omega(t,r,s)}
 {\omega(r,t,s)}.
\end{aligned}
\end{equation}
```

 The crossing on homogeneous vectors is $c(v_r\otimes w_s)=b(r,s)w_s\otimes v_r$, or 

```latex
\text{[D054]}
 =b(r,s)\text{[D055]}.
```

 [D054](../diagram-index.md#d054); [D055](../diagram-index.md#d055)

 For a monoid, $b(1,s)=b(s,1)=1$. The braiding is symmetric exactly when $b(r,s)b(s,r)=1,\forall r,s$.

**Proof.**

The two equations in [Equation 2F.9](../paper.md#eq-semigroup-hexagon) say that a crossing may be pulled past either side of a merge: 

```latex
\begin{aligned}
 \text{[D056]}
 &=\text{[D057]},\\[1ex]
 \text{[D058]}
 &=\text{[D059]}.
\end{aligned}
```

 [D056](../diagram-index.md#d056); [D057](../diagram-index.md#d057); [D058](../diagram-index.md#d058); [D059](../diagram-index.md#d059)

 An invertible crossing $k_{rs}\to k_{sr}$ requires $rs=sr$. It is then multiplication by some nonzero scalar $b(r,s)$ followed by the ordinary flip.

Moving $r$ past $s$ and $t$ in the first hexagon gives 

```latex
\omega(r,s,t)^{-1}b(r,s)\omega(s,r,t)b(r,t)
 \omega(s,t,r)^{-1},
```

 which gives the first equation in [Equation 2F.9](../paper.md#eq-semigroup-hexagon). The other hexagon gives the second. Conversely, these two equations give the hexagons on homogeneous vectors, hence on all graded spaces. The unit and symmetry statements follow immediately.

*End of proof.*

<a id="ai-statement-032"></a>


**Remark 2F.10.** [Source](../source.tex#L1897); [PDF p. 12](../source.pdf#page=12).


When $\omega=1$, the two equations simply say that $b$ is a bicharacter. For general $\omega$, commutativity alone is not enough. For groups, the pairs $(\omega,b)$ are the abelian $3$-cocycles; see [[EGNO15](../paper.md#bib-etgenios-tensor-categories), Section 8.4].

<a id="ai-statement-033"></a>


**Example 2F.11.** ($\Z/2\Z$ and the idempotent monoid) [Source](../source.tex#L1904); [PDF p. 12](../source.pdf#page=12).


Let $G_2=\{1,g\}$ with $g^2=1$. A normalized cocycle is determined by $\lambda=\omega(g,g,g)$, with $\lambda^2=1$. If $q=b(g,g)$, the hexagon gives $q^2=\lambda$, and 

```latex
\text{[D060]}
 =q\,\text{[D061]}.
```

 [D060](../diagram-index.md#d060); [D061](../diagram-index.md#d061)

 Here $g$ is its own dual.

For the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$, the cocycle is trivial and the same hexagon gives $q=q^2$, hence $q=1$: 

```latex
\text{[D062]}
 =\text{[D063]}.
```

 [D062](../diagram-index.md#d062); [D063](../diagram-index.md#d063)

 Thus its braiding is unique and symmetric, but $e$ has no dual.


<a id="section-2g"></a>

### 2G. Classification

<!-- Source: source.tex line 1923; PDF page 12. -->


We finish by explaining which choices of $\omega$ give the same category. We use monoid cohomology with trivial multiplicative coefficients, see e.g. [[CL24](../paper.md#bib-cele-cohomology-monoids), [Nov01](../paper.md#bib-no-semigroup-cohomology)].


<a id="lem-black-gauge"></a>


**Lemma 2G.1.** (Changing the vertices) [Source](../source.tex#L1928); [PDF p. 12](../source.pdf#page=12).


Let $z:S\times S\to k^\times$ be a $2$-cochain and replace the multiplication vertices by 

```latex
\text{[D064]}
 \longmapsto
 z(r,s)\text{[D065]},
 \qquad
 \text{[D066]}
 \longmapsto
 z(r,s)^{-1}\text{[D067]}.
```

 [D064](../diagram-index.md#d064); [D065](../diagram-index.md#d065); [D066](../diagram-index.md#d066); [D067](../diagram-index.md#d067)

 Then the new cocycle is given by [Equation 2A.2](../paper.md#eq-black-gauge): 

```latex
\omega'=\omega\,dz.
```


**Proof.**

Compare the two three-leaf trees. The right tree contributes $z(s,t)z(r,st)$, while the left tree contributes $z(r,s)^{-1}z(rs,t)^{-1}$. Hence 

```latex
\omega'(r,s,t)
 =
 \omega(r,s,t)
 \frac{z(s,t)z(r,st)}
      {z(rs,t)z(r,s)}
 =
 \omega(r,s,t)\,dz(r,s,t).
```

 The cancellation relations are unchanged because a merge and the matching split are rescaled by reciprocal factors.

*End of proof.*

Thus changing the chosen multiplication bases changes $\omega$ only by a coboundary.


<a id="thm-semigroup-cohomology"></a>


**Theorem 2G.2.** (Classification) [Source](../source.tex#L1966); [PDF p. 12](../source.pdf#page=12).


Finite semisimple semigroupal categories with simple labels $S$ and multiplication 

```latex
k_r\otimes k_s\cong k_{rs}
```

 are classified, up to equivalences preserving the labels, by $H^3(S,k^\times)$.

For a monoid, one uses normalized cocycles and monoidal equivalences. More generally, $\operatorname{Vec}_S^\omega$ and $\operatorname{Vec}_T^\eta$ are equivalent precisely when there is a semigroup isomorphism $f:S\to T$ such that 

```latex
[\omega]=f^*[\eta].
```


**Proof.**

Choose one simple object for each $s\in S$ and a basis of each one-dimensional multiplication space. Every associator is then a nonzero scalar $\omega(r,s,t)$, and the pentagon is exactly the cocycle equation.

Changing the multiplication bases changes $\omega$ by a coboundary, by [Lemma 2G.1](../paper.md#lem-black-gauge). Conversely, the tensor maps of an equivalence give such a change of bases, after relabelling the simples. This gives the stated classification. In the monoid case the unit maps may be normalized.

*End of proof.*

<a id="ai-statement-036"></a>


**Example 2G.3.** ($\Z/2\Z$ and the idempotent monoid) [Source](../source.tex#L1997); [PDF p. 13](../source.pdf#page=13).


The cocycle calculation in [Example 2C.8](../paper.md#ex-order-two-cocycles) gives 

```latex
H^3(G_2,k^\times)\cong\{\lambda\in k^\times:\lambda^2=1\},\qquad H^3(E_2,k^\times)=1.
```

 Thus $G_2$ has two classes when $\operatorname{char}k\ne2$ and one in characteristic $2$, while $E_2$ has one.

<a id="ai-statement-037"></a>


**Remark 2G.4.** (Groups) [Source](../source.tex#L2005); [PDF p. 13](../source.pdf#page=13).


For a finite group $G$ this recovers the pointed fusion categories $\operatorname{Vec}_G^\omega$. With the labels fixed, the classes are $H^3(G,k^\times)$; forgetting the labels also allows automorphisms of $G$.


