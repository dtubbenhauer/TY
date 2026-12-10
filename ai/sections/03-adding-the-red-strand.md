# 3. Adding the red strand

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-3"></a>

## 3. Adding the red strand

<!-- Source: source.tex line 2013; PDF page 13. -->


<a id="sec-semigroup-question"></a>


The black calculus of [Section 2](../paper.md#sec-pointed) works for every finite semigroup. We now add one new simple object $m$, drawn as a thicker red strand.


<a id="section-3a"></a>

### 3A. The proposed red calculus

<!-- Source: source.tex line 2019; PDF page 13. -->


Tensoring a black label with $m$ is supposed to leave $m$ unchanged. We represent the chosen identifications and their split versions by 

```latex
\text{[D068]},\quad \text{[D069]},
 \qquad
 \text{[D070]},\quad \text{[D071]}.
```

 [D068](../diagram-index.md#d068); [D069](../diagram-index.md#d069); [D070](../diagram-index.md#d070); [D071](../diagram-index.md#d071)

 We call these absorption vertices. Two red strands are different: they may fuse through black labels, 

```latex
\text{[D072]}:m\otimes m\longrightarrow x,
 \qquad
 \text{[D073]}:x\longrightarrow m\otimes m.
```

 [D072](../diagram-index.md#d072); [D073](../diagram-index.md#d073)

 The black label $x$ on the internal edge is the channel.

The literal TY rule keeps every black channel once: 

```latex
s\otimes m\cong m\cong m\otimes s,
 \qquad
 m\otimes m\cong\bigoplus_{x\in S}x,
 \qquad
 \operatorname{id}_{m\otimes m}=\sum_{x\in S}\text{[D074]}.
```

 [D074](../diagram-index.md#d074)

 Our main question is whether different fusion trees for these rules can be related by invertible reassociation maps.


<a id="section-3b"></a>

### 3B. The full-channel obstruction

<!-- Source: source.tex line 2047; PDF page 13. -->


<a id="sec-semigroup-obstruction"></a>


We start with our two monoids of order two.


<a id="ex-idempotent-obstruction"></a>


**Example 3B.1.** ($\Z/2\Z$ and the idempotent monoid) [Source](../source.tex#L2051); [PDF p. 13](../source.pdf#page=13).


First let $G_2=\{1,g\}$ with $g^2=1$. For the word $gmm$, both bracketings contain one copy of each simple. At roots $1$ and $g$ the fusion trees are 

```latex
\text{[D075]}
 \quad\longleftrightarrow\quad
 \text{[D076]},
 \qquad
 \text{[D077]}
 \quad\longleftrightarrow\quad
 \text{[D078]}.
```

 [D075](../diagram-index.md#d075); [D076](../diagram-index.md#d076); [D077](../diagram-index.md#d077); [D078](../diagram-index.md#d078)

 Thus left multiplication by $g$ merely swaps the two red-red channels $1$ and $g$.

Now let $E_2=\{1,e\}$ with $e^2=e$. The left bracketing still has one tree at each root, but on the right there is no root-$1$ tree and there are two root-$e$ trees: 

```latex
\begin{gather*}
\text{[D079]}
 \qquad\text{versus}\quad 0,\qquad
 \text{[D080]}
 \qquad\text{versus}\quad
 \text{[D081]},
 \quad
 \text{[D082]}.
\\
 (e\otimes m)\otimes m\cong1\oplus e,
 \qquad
 e\otimes(m\otimes m)\cong e\oplus e.
\end{gather*}
```

 [D079](../diagram-index.md#d079); [D080](../diagram-index.md#d080); [D081](../diagram-index.md#d081); [D082](../diagram-index.md#d082)

 Hence no invertible change of fusion tree can exist for the idempotent monoid.

Recall that $S$ is a nonempty finite semigroup.


<a id="thm-semigroup-obstruction"></a>


**Theorem 3B.2.** (The full channel rule forces a group) [Source](../source.tex#L2090); [PDF p. 14](../source.pdf#page=14).


Suppose a semisimple $k$-linear category has pairwise nonisomorphic simple objects $S\sqcup\{m\}$ and an additive tensor product such that the full subcategory on $S$ is semigroupal and 

```latex
s\otimes t=st,\qquad s\otimes m=m=m\otimes s,\qquad
 m\otimes m=\bigoplus_{x\in S}x.
```

 If there are invertible reassociation maps for the triples $smm$ and $mms$, then $S$ is a group.

**Proof.**

Fix $s,t\in S$. In the two bracketings of $smm$, the root-$t$ trees are 

```latex
\underbrace{\text{[D083]}}_{\text{one channel}}
 \qquad\longleftrightarrow\qquad
 \underbrace{\text{[D084]}}_
 {\text{one for each }x\text{ with }sx=t}.
```

 [D083](../diagram-index.md#d083); [D084](../diagram-index.md#d084)

 Indeed, 

```latex
(s\otimes m)\otimes m\cong\bigoplus_{x\in S}x,
 \qquad
 s\otimes(m\otimes m)\cong\bigoplus_{x\in S}sx.
```

 An isomorphism preserves every simple multiplicity. Thus $|\{x:sx=t\}|=1$ for all $s,t$, so every left translation is bijective. The same argument for $mms$ makes every right translation bijective.

Choose $s$ and solve $se=s$ and $fs=s$. From $s(ex)=(se)x=sx$ and $(xf)s=x(fs)=xs$, cancellation gives $ex=x=xf$ for all $x$. Hence $e=f$ is a two-sided identity. Solve $xy=e$ and $zx=e$; then $z=z(xy)=(zx)y=y$, so every $x$ has a two-sided inverse.

*End of proof.*


<a id="section-3c"></a>

### 3C. TY extensions over a semigroup

<!-- Source: source.tex line 2127; PDF page 14. -->


<a id="sec-unitization"></a>


The following is a main concept of this paper.

<a id="ai-statement-040"></a>


**Definition 3C.1.** [Source](../source.tex#L2131); [PDF p. 14](../source.pdf#page=14).


A *TY extension over $S$* consists of a semisimple $k$-linear category with pairwise nonisomorphic simple objects $S\sqcup\{m\}$ and additive tensor product such that the full subcategory on $S$ is semigroupal, 

```latex
s\otimes t=st,\qquad s\otimes m\cong m\cong m\otimes s,
 \qquad
 m\otimes m\cong\bigoplus_{x\in S} n_xx,
```

 with $n_x\in\{0,1\}$ not all zero, together with invertible reassociation maps involving $m$ satisfying the pentagon. If $S$ is a monoid, we require its identity to be the tensor unit.

<a id="ai-statement-041"></a>


**Remark 3C.2.** [Source](../source.tex#L2146); [PDF p. 14](../source.pdf#page=14).


[Lemma 3C.4](../paper.md#lem-stationary-channels) below determines the support of $m^2$ and its possible multiplicities in the case $n_x\in\mathbb Z_{\ge0}$ instead of $n_x\in\{0,1\}$. We however decided to study the "truly semigroupal" version with $n_x\in\{0,1\}$ instead of the more general $n_x\in\mathbb Z_{\ge0}$ version.

We first determine which black labels can occur in $m^2$. We then classify the local TY data and construct their extension to $S$.

The $smm$ and $mms$ reassociation maps preserve simple multiplicities, so


<a id="eq-stationary-channels"></a>


```latex
\begin{equation}
n_t=\sum_{sx=t}n_x=\sum_{xs=t}n_x
 \qquad(s,t\in S).
\end{equation}
```

 A nonempty subset $A\subseteq S$ is a two-sided ideal if $SA\cup AS\subseteq A$. If it is itself a group, it is called a group ideal; see, e.g., [[CP61](../paper.md#bib-clpr-semigroups)].


<a id="lem-stationary-channels"></a>


**Lemma 3C.4.** [Source](../source.tex#L2161); [PDF p. 14](../source.pdf#page=14).


The nonzero solutions of [Equation 3C.3](../paper.md#eq-stationary-channels) are exactly 

```latex
n_x=d\,\delta_{x\in A},
```

 where $d\ge1$ and $A$ is a group ideal of $S$.

**Proof.**

Let $A=\{x:n_x>0\}$. Positivity in [Equation 3C.3](../paper.md#eq-stationary-channels) gives $sA=A=As$. Since $S$ is finite, left and right multiplication by any $s\in S$ therefore permute $A$. The translation argument of [Theorem 3B.2](../paper.md#thm-semigroup-obstruction), applied to $A$, shows that $A$ is a group. Its own left translations are transitive, so all positive multiplicities $n_x$ are equal.

Conversely, let $e$ be the identity of a group ideal $A$. Then $se=ese=es$, and for $x\in A$, 

```latex
sx=(se)x,\qquad xs=x(es).
```

 Thus every left and right translation restricts to a permutation of $A$, so constant multiplicity on $A$ satisfies [Equation 3C.3](../paper.md#eq-stationary-channels).

*End of proof.*

Let $e$ be the identity of the group ideal $A$. Then 

```latex
\phi:S\longrightarrow A,\qquad \phi(s)=se=es,
```

 is a retraction: a semigroup homomorphism restricting to the identity on $A$. Moreover, 

```latex
sx=\phi(s)x,\qquad xs=x\phi(s)\qquad(x\in A).
```

 Thus an ambient black label acts on every red-red channel only through its image under $\phi$.

Suppose that $A$ is abelian and carries ordinary TY data $(\chi,\tau)$: a symmetric nondegenerate bicharacter 

```latex
\chi:A\times A\longrightarrow k^\times
```

 and a scalar $\tau\in k^\times$ with $|A|\tau^2=1$. These local data and their classification are derived in [Section 4](../paper.md#sec-classification). The ordinary TY calculus $\operatorname{TY}(A,\chi,\tau)$ on $A$ then extends to the ambient semigroup by replacing each black input $s$ in a recoupling coefficient by $\phi(s)$, while keeping $s$ itself on the boundary.


<a id="prop-group-ideal-extension"></a>


**Proposition 3C.5.** (Extension through a group ideal) [Source](../source.tex#L2210); [PDF p. 15](../source.pdf#page=15).


Let $S$ be a finite semigroup with an abelian group ideal $A$, and choose TY data $(\chi,\tau)$ on $A$. Then there is a TY extension over $S$ with


<a id="eq-group-ideal-rules"></a>


```latex
\begin{equation}
st=st,\qquad sm=ms=m,\qquad
 m^2=\bigoplus_{x\in A}x.
\end{equation}
```

 The full subcategory on $A\sqcup\{m\}$ is the ordinary TY category $\operatorname{TY}(A,\chi,\tau)$, and every positive tensor power of $m$ lies in this subcategory.

**Proof.**

Let $e$ be the identity of $A$ and put $\phi(s)=se=es$. Since 

```latex
\phi(st)=ste=(se)(te)=\phi(s)\phi(t)
```

 and 

```latex
sx=\phi(s)x,\qquad xs=x\phi(s)\qquad(x\in A),
```

 all admissible channels involving an ambient black label $s$ are the same as those for the group element $\phi(s)$.

Use the ordinary TY reassociation maps on $A$, replacing every ambient black input $s$ by $\phi(s)$. Each mixed pentagon then becomes the corresponding TY pentagon after applying $\phi$, while the all-black pentagons are those of the black calculus. Hence these maps define the required TY extension.

Restricting to $A\sqcup\{m\}$ recovers $\operatorname{TY}(A,\chi,\tau)$, so every positive tensor power of $m$ remains in this full subcategory.

If $S$ is a monoid, then $\phi(1)=e$; the corresponding unit associators are identities, so the identity of $S$ is the tensor unit.

*End of proof.*


<a id="ex-idempotent-restricted"></a>


**Example 3C.7.** (The idempotent monoid: keep one channel) [Source](../source.tex#L2249); [PDF p. 15](../source.pdf#page=15).


Let $E_2=\{1,e\}$ with $e^2=e$. Its group ideal is $A=\{e\}$, whose identity is $e$, and 

```latex
\phi(1)=\phi(e)=e.
```

 Thus 

```latex
e^2=e,\qquad em=me=m,\qquad m^2=e,
```

 or, diagrammatically, 

```latex
\text{[D085]}\,\text{[D086]}=\text{[D087]}.
```

 [D085](../diagram-index.md#d085); [D086](../diagram-index.md#d086); [D087](../diagram-index.md#d087)

 There is only one red-red channel. The multiplicity mismatch of [Example 3B.1](../paper.md#ex-idempotent-obstruction) has disappeared: both bracketings have the same simple summands.

<a id="ai-statement-045"></a>


**Example 3C.8.** (Two copies of the group) [Source](../source.tex#L2269); [PDF p. 15](../source.pdf#page=15).


Let 

```latex
S=A\times\{0,1\},
 \qquad
 (x,i)(y,j)=(xy,\min(i,j)).
```

 Then $A\times\{0\}$ is a group ideal and 

```latex
\phi(x,i)=(x,0).
```

 Thus the two copies of a black label act identically on red channels, although they remain distinct labels on the boundary. For trivial $A$, this is the idempotent monoid above.

A useful special case is obtained by adjoining a new global unit to an ordinary TY category. Let $\mathcal C=\operatorname{TY}(A,\chi,\tau)$, with group identity $e$, and put 

```latex
M=A\sqcup\{1\},
```

 where $1$ is a new identity and the product on $A$ is unchanged. Thus $A$ is a group ideal in $M$, but its identity $e$ is no longer the global identity.

Put 

```latex
\mathcal C^+=\operatorname{Vec}\oplus\mathcal C,
```

 with simples $\{1\}\sqcup A\sqcup\{m\}$ and no morphisms between $1$ and the old objects. Extend the tensor product by $1\otimes X=X=X\otimes1$.


<a id="prop-unitization"></a>


**Proposition 3C.9.** [Source](../source.tex#L2303); [PDF p. 16](../source.pdf#page=16).


The category $\mathcal C^+$ is a TY extension over $M$, with 

```latex
xm=mx=m\quad(x\in M),\qquad
 m^2=\bigoplus_{a\in A}a.
```

 Its tensor unit is the new object $1$. Every positive tensor power of $m$ lies in $\mathcal C$, and hence has the same endomorphism algebra in $\mathcal C^+$ as in $\mathcal C$.

**Proof.**

Use the old TY reassociation maps on $\mathcal C$ and identity maps whenever an input is the new unit. The pentagon is then either an old TY pentagon or reduces to identities. Positive tensor powers of $m$ contain only objects of $\mathcal C$.

*End of proof.*

In this example the old unit $e$ remains visible: 

```latex
\text{[D088]}\,\text{[D089]}
   =\sum_{a\in A}\text{[D090]},
 \qquad
 \Delta_e=\text{[D091]}:e\longrightarrow mm,
 \qquad
 p_e=\text{[D092]}:mm\longrightarrow e.
```

 [D088](../diagram-index.md#d088); [D089](../diagram-index.md#d089); [D090](../diagram-index.md#d090); [D091](../diagram-index.md#d091); [D092](../diagram-index.md#d092)

 Thus $p_e\Delta_e=\operatorname{id}_e$, but the $e$-edge cannot be erased: the global tensor unit is now $1$. This distinction will become important when strands are bent or closed.


<a id="section-3d"></a>

### 3D. A directed alternative

<!-- Source: source.tex line 2334; PDF page 16. -->


<a id="sec-skew-calculus"></a>


There is another way around [Theorem 3B.2](../paper.md#thm-semigroup-obstruction): keep all red-red channels, but drop invertibility of reassociation. The pentagon still makes sense for directed maps 

```latex
\alpha_{X,Y,Z}:(XY)Z\longrightarrow X(YZ).
```

 Such directed associators satisfying the pentagon, without unit data, define skew semimonoidal structures; see e.g. [[LS14](../paper.md#bib-last-skew-monoidal), Section 7]. We record the smallest example, but will not pursue this direction further.


<a id="prop-skew-idempotent"></a>


**Proposition 3D.1.** (The idempotent monoid with directed reassociation) [Source](../source.tex#L2346); [PDF p. 16](../source.pdf#page=16).


Let $E_2=\{1,e\}$ with $e^2=e$. On the split semisimple $k$-linear category with simples $1,e,m$ and rules 

```latex
1X=X1=X,\qquad em=me=m,\qquad m^2=1\oplus e,
```

 there are directed reassociation maps satisfying the pentagon.

For $\eta\in k$ with $\eta^2=1$, take all maps involving at most one $m$ to have coefficient $1$, and put 

```latex
\Pi=\operatorname{diag}(0,1)
```

 in the channel order $1,e$. The remaining blocks may be chosen as 

```latex
\begin{array}{c|cc}
 &\text{root }1&\text{root }e\\ \hline
\alpha_{e,m,m}&k\xrightarrow{0}0
 &k\xrightarrow{\binom{0}{1}}k^2\\[1ex]
\alpha_{m,m,e}&0\xrightarrow{0}k
 &k^2\xrightarrow{(0\;1)}k\\[1ex]
\alpha_{m,e,m}&0&1,
\end{array}
```

 together with 

```latex
\alpha_{1,m,m}=\alpha_{m,1,m}=\alpha_{m,m,1}=\Pi,
 \qquad
 \alpha_{m,m,m}=\eta\Pi.
```

 Thus reassociation simply kills every $1$-channel created by an $mm$-vertex. On the surviving $e$-channels the pentagon reduces to $\eta^2=1$.

**Proof.**

Both pentagon routes vanish on every discarded channel. On the surviving channels their coefficients agree whenever at least one input is black. For four red inputs the coefficients are $\eta^2$ and $1$, so the pentagon holds exactly when $\eta^2=1$.

*End of proof.*

The structure in [Proposition 3D.1](../paper.md#prop-skew-idempotent) has no left skew-monoidal unit at $1$. For any proposed unit maps $\lambda_m:1\otimes m\to m$ and $\rho_m:m\to m\otimes1$, the middle unit triangle requires 

```latex
(\operatorname{id}_m\otimes\lambda_m)\alpha_{m,1,m}(\rho_m\otimes\operatorname{id}_m)=\operatorname{id}_{mm}.
```

 The left-hand side kills the $1$-channel because $\alpha_{m,1,m}=\Pi$, whereas the identity preserves it. Different parenthesizations can even have different simple multiplicities. The fusion rules give 

```latex
\big((mm)m\big)m\cong2\cdot1\oplus2\cdot e,
 \qquad
 (mm)(mm)\cong1\oplus3\cdot e.
```


Thus the full-channel rule can be retained at the price of noninvertible reassociation. We will not use this directed structure below.


