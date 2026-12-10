# 7. Duality and traces

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

<a id="section-7"></a>

## 7. Duality and traces

<!-- Source: source.tex line 4570; PDF page 42. -->


<a id="sec-duality"></a>


Can the new red strand bend? A bend has to start or end at a tensor unit. The answer is therefore local: the TY part on $A\sqcup\{m\}$ has unit $e$, while the full semigroup category may have a different global unit $1$.


<a id="section-7a"></a>

### 7A. Local and global duals

<!-- Source: source.tex line 4577; PDF page 43. -->


Recall that local means on $A$ and global on $S$.


<a id="prop-ambient-duals"></a>


**Proposition 7A.1.** (Local and global duals) [Source](../source.tex#L4581); [PDF p. 43](../source.pdf#page=43).


For a monoid $S$, neither $m$ nor any $a\in A$ has an ambient dual when $A\subsetneq S$. A black simple $s$ has one exactly when $s\in S^\times$, with dual $s^{-1}$ and the ordinary black pivotal calculus. Thus $\mathcal C_S$ is rigid exactly when $S=A$. For nonunital $S$, $\mathcal C_S$ has no unit with which to define rigidity; $\mathcal C_A$ is rigid with unit $e$.

**Proof.**

A group ideal containing the global $1$ equals $S$. In the proper case, tensoring $m$ or a label of $A$ with any object has no global-unit summand. Evaluation to $1$ is zero and cannot satisfy a snake. For a black label $s$, a nonzero evaluation requires a black summand $t$ with $ts=1$ or $st=1$. In a finite monoid a one-sided inverse is two-sided, so $s$ must be a unit. Conversely its inverse gives [Equation 2F.3](../paper.md#eq-pointed-bends). The duals in $\mathcal C_A$ are described below.

*End of proof.*

<a id="ai-statement-108"></a>


**Example 7A.2.** (The idempotent monoid: the missing bend) [Source](../source.tex#L4600); [PDF p. 43](../source.pdf#page=43).


For $E_2=\{1,e\}$ with $e^2=e$, there is one nonunit label, $e$, and its rules are 

```latex
\begin{equation*}
\mu=\text{[D330]},\qquad \Delta=\text{[D331]},\qquad
 \text{[D332]}=\text{[D333]},\qquad
 \text{[D334]}=\text{[D335]}\,\text{[D336]}.
\end{equation*}
```

 [D330](../diagram-index.md#d330); [D331](../diagram-index.md#d331); [D332](../diagram-index.md#d332); [D333](../diagram-index.md#d333); [D334](../diagram-index.md#d334); [D335](../diagram-index.md#d335); [D336](../diagram-index.md#d336)

 The associator and multiplication were described in [Section 2](../paper.md#sec-pointed). But 

```latex
\operatorname{Hom}(e\otimes e,1)=\operatorname{Hom}(1,e\otimes e)=0.
```

 The split and merge have an $e$-leg, which cannot be erased. They therefore give no categorical $e$-loop.

The same point is even more visible in the restricted red extension of [Example 3C.7](../paper.md#ex-idempotent-restricted). There $A=\{e\}$ and $m^2=e$, so the only possible red bends are 

```latex
\text{[D337]}:e\longrightarrow mm,
 \qquad
 \text{[D338]}:mm\longrightarrow e.
```

 [D337](../diagram-index.md#d337); [D338](../diagram-index.md#d338)

 These are bends for the local unit $e$, not for the global unit $1$.

For [Example 5A.3](../paper.md#ex-proper-group-ideal), $mm=e\oplus a$, so $\operatorname{Hom}_{\mathcal C_S}(1,mm)=\operatorname{Hom}_{\mathcal C_S}(mm,1)=0$.

The local red bends are the maps 

```latex
\begin{equation*}
\operatorname{coev}_m^A=\text{[D339]}:e\longrightarrow mm,\qquad
 \operatorname{ev}_m^A=\tau^{-1}\text{[D340]}:mm\longrightarrow e.
\end{equation*}
```

 [D339](../diagram-index.md#d339); [D340](../diagram-index.md#d340)

 Write $\ell_m=p_{em}^m$ and $r_m=p_{me}^m$ for local unit comparisons. The first snake is 

```latex
r_m(\operatorname{id}_m\otimes\operatorname{ev}_m^A)\alpha_{m,m,m}
 (\operatorname{coev}_m^A\otimes\operatorname{id}_m)\ell_m^{-1}=\operatorname{id}_m.
```

 The other reverses the bend and uses $\alpha^{-1}$. Including the local unit comparisons, the two tree diagrams (the local snake identities) are 

```latex
\begin{equation*}
\tau^{-1}\text{[D341]}=\text{[D342]}
 =\tau^{-1}\text{[D343]}.
\end{equation*}
```

 [D341](../diagram-index.md#d341); [D342](../diagram-index.md#d342); [D343](../diagram-index.md#d343)

 In each picture, the cup and cap select the $e$-channel. The selected Fourier entry is $\tau$, which cancels the cap factor $\tau^{-1}$.

For the bending calculations, we work in $\mathcal C_A\simeq\operatorname{Add}(\mathcal D(A,\chi,\tau))$ and write $1_A=e$ as $1$. To read the pictures in $\mathcal C_S$, put back the $e$-boundary and local unit comparisons.

<a id="ai-statement-109"></a>


**Remark 7A.3.** [Source](../source.tex#L4652); [PDF p. 43](../source.pdf#page=43).


Adjunction can be formulated even when no genuine unit object is present. A bicategorical framework for this is developed in [[KMZ22](../paper.md#bib-komazh-adjunction)]; see also [[Str24](../paper.md#bib-st-adjunction)] for the corresponding theory of adjunctions in semigroup categories. Our situation is slightly different: the group ideal has its own local unit, while ambient duality is measured against the global unit.


<a id="section-7b"></a>

### 7B. Cups and caps

<!-- Source: source.tex line 4661; PDF page 44. -->


We use left duals, with $\operatorname{coev}_X:1\to X\otimes X^*$ and $\operatorname{ev}_X:X^*\otimes X\to1$. On the simple labels put


<a id="eq-duality"></a>


```latex
\begin{equation}
a^*=a^{-1},\quad m^*=m,\qquad
 \operatorname{coev}_a=i_{a,a^{-1}}^1,\quad \operatorname{ev}_a=p_{a^{-1},a}^1,
 \qquad \operatorname{coev}_m=i_1,\quad \operatorname{ev}_m=\tau^{-1}p_1.
\end{equation}
```

 The corresponding cups and caps are 

```latex
\begin{equation*}
\begin{gathered}
 \text{[D344]}=\text{[D345]},
 \text{[D346]}=\tau^{-1}\text{[D347]},
 \operatorname{coev}_a=\text{[D348]},
 \operatorname{ev}_a=\text{[D349]}.
\end{gathered}
\end{equation*}
```

 [D344](../diagram-index.md#d344); [D345](../diagram-index.md#d345); [D346](../diagram-index.md#d346); [D347](../diagram-index.md#d347); [D348](../diagram-index.md#d348); [D349](../diagram-index.md#d349)


<a id="lem-snakes"></a>


**Lemma 7B.2.** (Snake identities) [Source](../source.tex#L4680); [PDF p. 44](../source.pdf#page=44).


The maps [Equation 7B.1](../paper.md#eq-duality) make $\operatorname{Add}(\mathcal D(A,\chi,\tau))$ rigid.

**Proof.**

For group labels, use [Lemma 2F.4](../paper.md#lem-pointed-duality). In the skeletal TY model, the two $m$-snakes are 

```latex
\begin{aligned}
 (\operatorname{id}_m\otimes\operatorname{ev}_m)\alpha_{m,m,m}
 (\operatorname{coev}_m\otimes\operatorname{id}_m)&=\operatorname{id}_m,\\
 (\operatorname{ev}_m\otimes\operatorname{id}_m)\alpha_{m,m,m}^{-1}
 (\operatorname{id}_m\otimes\operatorname{coev}_m)&=\operatorname{id}_m.
\end{aligned}
```

 The cup and cap select the $(1,1)$ entries of $F$ and $F^{-1}$, respectively. Both give $\tau^{-1}\tau\operatorname{id}_m=\operatorname{id}_m$:


<a id="eq-snake-picture"></a>


```latex
\begin{equation}
\text{[D350]}
 =\text{[D351]}=
 \text{[D352]}.
\end{equation}
```

 [D350](../diagram-index.md#d350); [D351](../diagram-index.md#d351); [D352](../diagram-index.md#d352)

 Duals of words reverse their order; duality extends to finite direct sums.

*End of proof.*

The factor on the cap is necessary: with cup $i_1$ and cap $p_1$ the snake would be $\tau\operatorname{id}_m$. The resulting raw loop is 

```latex
\begin{equation*}
\text{[D353]}=\operatorname{ev}_m\operatorname{coev}_m=\tau^{-1}.
\end{equation*}
```

 [D353](../diagram-index.md#d353)


<a id="section-7c"></a>

### 7C. The Temperley--Lieb operators

<!-- Source: source.tex line 4711; PDF page 44. -->


We denote by $\mathrm{TL}_n(\delta)$ the usual Temperley--Lieb algebra with parameter $\delta$ and $n$ strands.


<a id="prop-tl"></a>


**Proposition 7C.1.** [Source](../source.tex#L4716); [PDF p. 44](../source.pdf#page=44).


For $n\ge2$ let $e_1^{(i)}$ be the unit-channel idempotent on positions $i,i+1$ of $m^n$, and put $U_i=\tau^{-1}e_1^{(i)},\qquad \delta=\tau^{-1}$. (In ambient notation, $U_i=\tau^{-1}e_e^{(i)}$.) They satisfy


<a id="eq-tl"></a>


```latex
\begin{equation}
U_i^2=\delta U_i,\qquad
 U_iU_{i+1}U_i=U_i,\qquad
 U_{i+1}U_iU_{i+1}=U_{i+1},\qquad
 U_iU_j=U_jU_i\quad(|i-j|>1).
\end{equation}
```

 They therefore define a representation of $\mathrm{TL}_n(\delta)$ on $m^n$.

**Proof.**

In the fixed cup--cap normalization, stacking two generators creates one raw loop: 

```latex
\text{[D354]}=\text{[D355]}\,\text{[D356]}
 =\delta\text{[D357]}.
```

 [D354](../diagram-index.md#d354); [D355](../diagram-index.md#d355); [D356](../diagram-index.md#d356); [D357](../diagram-index.md#d357)

 For adjacent generators, resolve the three unit channels and use [Equation 6A.6](../paper.md#eq-adjacent-diagonal): 

```latex
\text{[D358]}
 =\tau^{-3}\text{[D359]}
 =\frac{\tau^{-3}}N\text{[D360]}
 =\text{[D361]}.
```

 [D358](../diagram-index.md#d358); [D359](../diagram-index.md#d359); [D360](../diagram-index.md#d360); [D361](../diagram-index.md#d361)

 Here $N\tau^2=1$. The other sandwich uses the same cancellation with the right pair fixed. Disjoint cup--cap diagrams commute by interchange.

*End of proof.*

With the cup and cap of [Equation 7B.1](../paper.md#eq-duality), the operators are 

```latex
\begin{equation*}
U_i=\operatorname{id}^{\otimes(i-1)}\otimes\text{[D362]}\otimes\operatorname{id}^{\otimes(n-i-1)}.
\end{equation*}
```

 [D362](../diagram-index.md#d362)

 For $N>2$, these operators do not generate the whole endomorphism algebra: already on two strands, $1,U_1$ span a two-dimensional subalgebra of the $N$-dimensional algebra $\operatorname{End}(mm)$.

For the order-four datum [Equation 4E.7](../paper.md#eq-z4), these two dimensions are $2$ and $4$.

### The order-two case

This is closely related to the familiar Ising/Jones--Clifford picture, see e.g. [[EG23](../paper.md#bib-evga-ty-potts), [ILZ19](../paper.md#bib-iolezh-jones)]. Over $\mathbb C$, let $A=G_2=\{1,g\}$ with $g^2=1$, $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$. Put $\delta=\tau^{-1}=\nu\sqrt2$. With the normalization above, the cup is $i_1$, the cap is $\delta p_1$, and $U=\delta e_1$. Hence


<a id="eq-z2-resolution"></a>


```latex
\begin{equation}
\text{[D363]}=\text{[D364]}+\text{[D365]},\qquad
 \text{[D366]}=\text{[D367]}-\delta^{-1}\text{[D368]}.
\end{equation}
```

 [D363](../diagram-index.md#d363); [D364](../diagram-index.md#d364); [D365](../diagram-index.md#d365); [D366](../diagram-index.md#d366); [D367](../diagram-index.md#d367); [D368](../diagram-index.md#d368)

 The raw red loop is 

```latex
\text{[D369]}=\delta.
```

 [D369](../diagram-index.md#d369)

 In this case the cup--cap operators already generate the whole red endomorphism algebra. Set $U_i=\delta e_1^{(i)}$. The first two Temperley--Lieb relations take the form 

```latex
\begin{equation*}
\text{[D370]}=\delta\text{[D371]},\qquad
 \text{[D372]}=\text{[D373]}.
\end{equation*}
```

 [D370](../diagram-index.md#d370); [D371](../diagram-index.md#d371); [D372](../diagram-index.md#d372); [D373](../diagram-index.md#d373)

 On three strands there is one further relation: 

```latex
\begin{equation*}
\text{[D374]}
 -\delta\left(\text{[D375]}+\text{[D376]}\right)
 +\text{[D377]}+\text{[D378]}=0.
\end{equation*}
```

 [D374](../diagram-index.md#d374); [D375](../diagram-index.md#d375); [D376](../diagram-index.md#d376); [D377](../diagram-index.md#d377); [D378](../diagram-index.md#d378)

 The last two terms are $U_1U_2$ and $U_2U_1$, respectively. The cups and caps in these drawings have the fixed normalisation of [Equation 7C.3](../paper.md#eq-z2-resolution).


<a id="prop-z2-tl-quotient"></a>


**Proposition 7C.4.** [Source](../source.tex#L4792); [PDF p. 45](../source.pdf#page=45).


For $n\ge2$, the algebra $\operatorname{End}(m^n)$ is generated by $U_1,\ldots,U_{n-1}$, subject to the Temperley--Lieb relations [Equation 7C.2](../paper.md#eq-tl) and the local relations 

```latex
\begin{equation*}
1-\delta(U_i+U_{i+1})+U_iU_{i+1}+U_{i+1}U_i=0
 \qquad(1\le i\le n-2).
\end{equation*}
```

 Its dimension is $2^{n-1}$.

**Proof.**

Put $s_i=e_1^{(i)}-e_{g}^{(i)}=\delta U_i-1$. [Theorem 6C.1](../paper.md#thm-centralizers), with $x=y=g$, presents $\operatorname{End}(m^n)$ by 

```latex
\begin{equation*}
s_i^2=1,\qquad s_is_{i+1}=-s_{i+1}s_i,\qquad
 s_is_j=s_js_i\quad(|i-j|>1).
\end{equation*}
```

 Since $\delta^2=2$, the equality $s_i^2=1$ is equivalent to $U_i^2=\delta U_i$, and 

```latex
s_is_{i+1}+s_{i+1}s_i
 =2\bigl(1-\delta(U_i+U_{i+1})
          +U_iU_{i+1}+U_{i+1}U_i\bigr).
```

 Far commutativity is preserved by this change of generators. These relations also imply the sandwich relation: for adjacent $s=s_i$ and $t=s_{i+1}$, 

```latex
(1+s)(1+t)(1+s)=2(1+s),
```

 so $U_iU_{i+1}U_i=U_i$. Hence the two presentations are equivalent. Their ordered basis is $s_1^{\epsilon_1}\cdots s_{n-1}^{\epsilon_{n-1}}$ with $\epsilon_i\in\{0,1\}$.

*End of proof.*

The generators and their adjacent relation are 

```latex
\begin{equation*}
\text{[D379]}=\text{[D380]}-\text{[D381]},\qquad
 \text{[D382]}=-\text{[D383]}.
\end{equation*}
```

 [D379](../diagram-index.md#d379); [D380](../diagram-index.md#d380); [D381](../diagram-index.md#d381); [D382](../diagram-index.md#d382); [D383](../diagram-index.md#d383)

 The coupon $s$ always acts on the two strands that meet it.


<a id="ex-z2-word"></a>


**Example 7C.5.** (Reducing a word) [Source](../source.tex#L4834); [PDF p. 45](../source.pdf#page=45).


On four strands, move $s_1$ past $s_3$ and then past $s_2$: 

```latex
s_1s_2s_3s_1s_2s_3
 =s_1s_2s_1s_3s_2s_3
 =-s_2s_3s_2s_3=1.
```

 With all four boundary strands shown, 

```latex
\begin{equation*}
\text{[D384]}
 =-\text{[D385]}=\text{[D386]}.
\end{equation*}
```

 [D384](../diagram-index.md#d384); [D385](../diagram-index.md#d385); [D386](../diagram-index.md#d386)

 The word is reduced.


<a id="section-7d"></a>

### 7D. Pivotal structures on the local category

<!-- Source: source.tex line 4849; PDF page 46. -->


A pivotal structure makes it possible to turn coupons and close diagrams. For the chosen duality, it is determined by one scalar on $m$.


<a id="prop-pivotal"></a>


**Proposition 7D.1.** [Source](../source.tex#L4854); [PDF p. 46](../source.pdf#page=46).


For the duality [Equation 7B.1](../paper.md#eq-duality), the pivotal structures are


<a id="eq-pivotal"></a>


```latex
\begin{equation}
j_a=\operatorname{id}_a\quad(a\in A),\qquad j_m=\rho\operatorname{id}_m,
 \qquad\rho\in k^\times,\quad\rho^2=1.
\end{equation}
```

 All are spherical; there is one choice in characteristic $2$ and two otherwise. Their dimensions are


<a id="eq-dimensions"></a>


```latex
\begin{equation}
d_a=1,\qquad d_m=\rho\tau^{-1}.
\end{equation}
```

 Over $\mathbb C$, the pivotal structure with positive dimensions is $\rho=\nu$ and has $d_m=\sqrt N$.

**Proof.**

For the duality [Equation 7B.1](../paper.md#eq-duality), the tensor comparison $s^*r^*\to(rs)^*$ has the following coefficients on the $t^*$-channel: 

```latex
\begin{array}{c|cccc}
 (r,s;t)&(a,b;ab)&(a,m;m)&(m,a;m)&(m,m;a)\\\hline
 \text{coefficient}&1&1&1&\tau^{-1}
 \end{array}.
```

 The last entry is $\tau^{-2}(F^{-1})_{1,a}=\tau^{-1}$; the other entries come from the unit and permutation associators. Each agrees with the coefficient for $(s^*,r^*;t^*)$, so the double-dual tensor comparison is the identity. Thus identity maps on simples extend to a pivotal structure. Any other differs by a tensor-compatible automorphism $\gamma$ of the identity functor. Its components on simples are scalars. The rule $a\otimes m=m$ forces $\gamma_a=1$, and the unit summand of $m\otimes m$ forces $\gamma_m^2=1$. Conversely, either allowed value of $\gamma_m$ respects every fusion vertex.

For the right pivotal trace use 

```latex
\begin{equation*}
\operatorname{tr}_j(f)=\operatorname{ev}_{X^*}(j_Xf\otimes\operatorname{id}_{X^*})\operatorname{coev}_X.
\end{equation*}
```

 Substituting [Equation 7B.1](../paper.md#eq-duality) gives [Equation 7D.3](../paper.md#eq-dimensions). The left dimensions are also $1$ on group labels and $\rho\tau^{-1}$ on $m=m^*$. By semisimplicity it suffices to compare traces on simple identities, so all these structures are spherical.

*End of proof.*

On an $m$-loop, the pivotal factor is drawn as a $\rho$-coupon:


<a id="eq-loop-flag"></a>


```latex
\begin{equation}
\text{[D387]}=\rho\tau^{-1},\qquad\text{[D388]}=1.
\end{equation}
```

 [D387](../diagram-index.md#d387); [D388](../diagram-index.md#d388)

 Here the cap is $\operatorname{ev}_{m^*}$ and the cup is $\operatorname{coev}_m$. The right evaluation and coevaluation are 

```latex
\begin{equation*}
\widetilde\operatorname{ev}_m=\rho\tau^{-1}p_1,
 \qquad \widetilde\operatorname{coev}_m=\rho i_1.
\end{equation*}
```

 Over $\mathbb C$, for $\tau<0$ the raw loop is $-\sqrt N$; the canonical pivotal flag changes its value to $\sqrt N$.


<a id="rem-separability"></a>


**Remark 7D.5.** (Global dimension and separability) [Source](../source.tex#L4910); [PDF p. 46](../source.pdf#page=46).


The spherical dimensions give 

```latex
\dim\big(\operatorname{TY}(A,\chi,\tau)\big)=\sum_{a\in A}d_a^2+d_m^2=2N\in k.
```

 A fusion category is called separable when its global dimension is nonzero [[Eti18](../paper.md#bib-et-faithful-lifting), Introduction]. Here this is equivalent to $2N\ne0$ in $k$. For odd $N$ in characteristic $2$, it is semisimple and rigid but the lifting theorem [[ENO05](../paper.md#bib-etnios-fusion), Theorem 9.3] does not apply. (Separability here concerns global dimension, independently of whether a braiding is nondegenerate.)

<a id="ai-statement-116"></a>


**Example 7D.6.** (The two loop normalizations for \(\Z/2\Z\)) [Source](../source.tex#L4924); [PDF p. 47](../source.pdf#page=47).


For the canonical pivotal choice $\rho=\nu$, the raw and spherical red loops are 

```latex
\begin{equation*}
\text{[D389]}=\nu\sqrt2,\qquad
 \text{[D390]}=\sqrt2.
\end{equation*}
```

 [D389](../diagram-index.md#d389); [D390](../diagram-index.md#d390)

 Thus changing the sign of $\tau$ changes the raw cup--cap loop but not the positive spherical dimension.


<a id="section-7e"></a>

### 7E. Pivotal isotopy and vertex slides

<!-- Source: source.tex line 4935; PDF page 47. -->


<a id="sec-pivotal-isotopy"></a>


We straighten snakes and slide vertices around cups and caps, as in [[RT16](../paper.md#bib-rotu-symmetric-webs), (18)--(19)]. The chosen vertex bases account for the scalar factors below.


<a id="lem-snakes2"></a>


**Lemma 7E.1.** (Straightening bends) [Source](../source.tex#L4941); [PDF p. 47](../source.pdf#page=47).


All four snake diagrams straighten to the identity. For the right duality of $m$, 

```latex
\begin{equation*}
\text{[D391]}
 =\rho^2\text{[D392]}
 =\text{[D393]}
 =\text{[D394]}.
\end{equation*}
```

 [D391](../diagram-index.md#d391); [D392](../diagram-index.md#d392); [D393](../diagram-index.md#d393); [D394](../diagram-index.md#d394)

 Straightening preserves the edge labels and whether the bend is left or right.

**Proof.**

The left snakes are [Equation 7B.3](../paper.md#eq-snake-picture), and the corresponding group-labelled snakes use $a^*=a^{-1}$. The right snakes use $\widetilde\operatorname{coev}$ and $\widetilde\operatorname{ev}$; their two flags contribute $\rho^2=1$.

*End of proof.*

Put $\epsilon_a=1$ and $\epsilon_m=\rho$. Then $\widetilde\operatorname{coev}_r=\epsilon_r i_{r^*,r}^1$ and $\widetilde\operatorname{ev}_r=\epsilon_r\operatorname{ev}_{r^*}$ on simples. For a merge $p=p_{rs}^t$, bending its left or right input gives 

```latex
\mathcal L(p)
 =(\operatorname{id}_{r^*}\otimes p)
   (\widetilde\operatorname{coev}_r\otimes\operatorname{id}_s)
 :s\longrightarrow r^*t,
 \qquad
 \mathcal R(p)
 =(p\otimes\operatorname{id}_{s^*})
   (\operatorname{id}_r\otimes\operatorname{coev}_s)
 :r\longrightarrow ts^*.
```


<a id="prop-isotopy-slides"></a>


**Lemma 7E.2.** (Cup and cap slides) [Source](../source.tex#L4977); [PDF p. 47](../source.pdf#page=47).


The cup slides are


<a id="eq-isotopy-cup-slides"></a>


```latex
\begin{equation}
\begin{aligned}
 \text{[D395]}
 =\kappa_L(r,s;t)\,\text{[D396]},\quad
 \text{[D397]}
 =\kappa_R(r,s;t)\,\text{[D398]},
\end{aligned}
\end{equation}
```

 [D395](../diagram-index.md#d395); [D396](../diagram-index.md#d396); [D397](../diagram-index.md#d397); [D398](../diagram-index.md#d398)

 where


<a id="eq-isotopy-coefficients"></a>


```latex
\begin{equation}
\begin{array}{c|c|c|c|c}
 r&s&t&\kappa_L(r,s;t)&\kappa_R(r,s;t)\\\hline
 a&b&ab&1&1\\
 a&m&m&1&1\\
 m&a&m&\rho&1\\
 m&m&a&\rho\tau&\tau
\end{array}
\qquad(a,b\in A).
\end{equation}
```

 The inverse cap slides have reciprocal coefficients: 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D399]}
 =\kappa_L(r,s;t)^{-1}\,\text{[D400]},\quad
 \text{[D401]}
 =\kappa_R(r,s;t)^{-1}\,\text{[D402]}.
\end{aligned}
\end{equation*}
```

 [D399](../diagram-index.md#d399); [D400](../diagram-index.md#d400); [D401](../diagram-index.md#d401); [D402](../diagram-index.md#d402)

 The lower splitting vertices are $i_{r^*,t}^s$ and $i_{t,s^*}^r$, respectively.

**Proof.**

The two cup slides in [Equation 7E.3](../paper.md#eq-isotopy-cup-slides) give 

```latex
\kappa_L(r,s;t)=\epsilon_r F^{r^*rs;s}_{t,1},
 \qquad
 \kappa_R(r,s;t)
 =\bigl((F^{rss^*;r})^{-1}\bigr)_{t,1}.
```

 The scalar and permutation entries are $1$, while the three-$m$ entry is $\tau$. This gives [Equation 7E.4](../paper.md#eq-isotopy-coefficients). In the first slide the factor $\epsilon_r$ is already part of the right cup.

Undoing either bend produces a snake, so [Lemma 7E.1](../paper.md#lem-snakes2) gives the reciprocal coefficients for the cap slides.

*End of proof.*


<a id="ex-isotopy-channel"></a>


**Example 7E.5.** (Bending a channel vertex) [Source](../source.tex#L5028); [PDF p. 48](../source.pdf#page=48).


The last row of [Equation 7E.4](../paper.md#eq-isotopy-coefficients) gives, for every $a\in A$, 

```latex
\begin{equation*}
\text{[D403]}
 =\tau\text{[D404]},\qquad
 \text{[D405]}
 =\rho\tau\text{[D406]}.
\end{equation*}
```

 [D403](../diagram-index.md#d403); [D404](../diagram-index.md#d404); [D405](../diagram-index.md#d405); [D406](../diagram-index.md#d406)

 Over $\mathbb C$, for $A=G_2$ with $\tau=1/\sqrt2$ and $\rho=1$, both coefficients are $1/\sqrt2$, and the inverse cap slides have coefficient $\sqrt2$. With $\tau=-1/\sqrt2$ and the canonical choice $\rho=-1$, the right and left cup slides instead have coefficients $-1/\sqrt2$ and $1/\sqrt2$, respectively.


<a id="lem-turning-coupons"></a>


**Lemma 7E.6.** (Turning coupons and closing diagrams) [Source](../source.tex#L5044); [PDF p. 48](../source.pdf#page=48).


Turning a coupon twice gives its double dual. Under the pivotal identifications, 

```latex
\begin{equation*}
\text{[D407]}=\text{[D408]},
 \qquad
 j_Yf=f^{**}j_X
\end{equation*}
```

 [D407](../diagram-index.md#d407); [D408](../diagram-index.md#d408)

 for every $f:X\to Y$. Hence a full turn preserves the map.

Together with progressive isotopy, interchange, [Lemma 7E.1](../paper.md#lem-snakes2) and [Lemma 7E.2](../paper.md#prop-isotopy-slides), coupons may be moved past cups and caps. Bent labels are dualized and the incident edge order is preserved. Sphericality identifies left and right closures.

**Proof.**

The first statement is the naturality of the pivotal structure. Decomposing a turn or closure into snakes and cup or cap slides gives the remaining claims. The scalar factors are those of [Equation 7E.4](../paper.md#eq-isotopy-coefficients).

*End of proof.*

Loop values are given in [Equation 7D.4](../paper.md#eq-loop-flag). Crossings require the braiding and framed isotopies of [Section 8](../paper.md#sec-braiding).

Even though $m^*=m$, the pivotal factors remain. We can see this by rotating a cup.


<a id="prop-cup-rotation"></a>


**Proposition 7E.7.** (Rotation of the unit cup) [Source](../source.tex#L5075); [PDF p. 48](../source.pdf#page=48).


For $f:1\to mm$, bend its first output by 

```latex
h_f=(\operatorname{ev}_m\otimes\operatorname{id}_m)\alpha^{-1}_{m^*,m,m}
       (\operatorname{id}_{m^*}\otimes f):m^*\longrightarrow m,
 \qquad
 \mathcal R_2(f)
 =(\operatorname{id}_m\otimes j_m^{-1})(h_f\otimes\operatorname{id}_{m^{**}})
       \operatorname{coev}_{m^*}.
```

 For the unit cup, 

```latex
\begin{equation*}
\mathcal R_2(i_1)=\rho i_1,
 \qquad
 \text{[D409]}
 =\rho\text{[D410]}.
\end{equation*}
```

 [D409](../diagram-index.md#d409); [D410](../diagram-index.md#d410)

 Thus rotation has trace $\rho$ on $\operatorname{Hom}(1,mm)$. Over $\mathbb C$, this is the usual second Frobenius--Schur indicator, and for the canonical pivotal structure $\nu_2(m)=\nu$.

**Proof.**

By the snake identity, $h_{i_1}=\operatorname{id}_m$. Since $m^*=m$ and $j_m^{-1}=\rho\operatorname{id}_m$, the rotated cup is $\rho i_1$. As $\operatorname{Hom}(1,mm)$ is one-dimensional with basis $i_1$, its trace is $\rho$. Over $\mathbb C$, this agrees with the second indicator of [[Shi11](../paper.md#bib-shi-ty-indicators), Section 2.2].

*End of proof.*

<a id="ai-statement-122"></a>


**Remark 7E.8.** [Source](../source.tex#L5105); [PDF p. 48](../source.pdf#page=48).


The rotation uses only cups, caps and the pivotal structure.

Over $\mathbb C$, for $A=\mathbb Z/3\mathbb Z$, the two signs of $\tau$ leave the channel matrices unchanged but give opposite canonical cup rotations.


<a id="section-7f"></a>

### 7F. Closing red diagrams

<!-- Source: source.tex line 5112; PDF page 48. -->


Restoring the local boundary $e$, closure with the chosen pivotal bends gives, for $n\ge1$, 

```latex
\operatorname{Tr}_j^A:\operatorname{End}_{\mathcal C_S}(m^n)\longrightarrow
 \operatorname{End}_{\mathcal C_S}(e)=k\operatorname{id}_e,\qquad f\longmapsto\operatorname{tr}_j(f)\operatorname{id}_e,
```

 where $\operatorname{tr}_j(f)$ denotes its scalar coefficient. The remaining $e$-edge records that this is a local trace. In scalar calculations inside $\mathcal C_A$ we continue to write $e$ as $1$. For the identity on $m$, 

```latex
\begin{equation*}
\operatorname{Tr}_j^A(\operatorname{id}_m)
 =\rho\tau^{-1}\text{[D411]}=d_m\,\text{[D412]}.
\end{equation*}
```

 [D411](../diagram-index.md#d411); [D412](../diagram-index.md#d412)

 Closing only some strands leaves an endomorphism of the remaining positive red power. The channel evaluations and cyclicity therefore apply to $B_n=\operatorname{End}_{\mathcal C_S}(m^n)$, as does the normalized trace below.


<a id="lem-channel-trace"></a>


**Lemma 7F.1.** [Source](../source.tex#L5131); [PDF p. 49](../source.pdf#page=49).


With any pivotal choice, 

```latex
\begin{equation*}
\operatorname{tr}_j(e_a)=1,\qquad
 \operatorname{ptr}_{2,j}(e_a)=d_m^{-1}\operatorname{id}_m,
 \qquad \operatorname{tr}_j(M_{a,c})=\delta_{a,c}d_m.
\end{equation*}
```

 Here $\operatorname{ptr}_{2,j}$ closes the second strand of $mm$.

**Proof.**

Close the two strands and move the cut past the splitting vertex. The split--fusion bubble cancels, leaving the channel strand: 

```latex
\begin{equation*}
\text{[D413]}=\text{[D414]}=1.
\end{equation*}
```

 [D413](../diagram-index.md#d413); [D414](../diagram-index.md#d414)

 With only the second strand closed, the result belongs to $\operatorname{End}(m)=k\operatorname{id}_m$. If its scalar is $z$, closing the remaining strand gives $zd_m=1$; hence $z=d_m^{-1}$. For a three-strand tree pair the same cyclic cancellation gives 

```latex
\text{[D415]}=\delta_{a,c}\text{[D416]}
 =\delta_{a,c}d_m.
```

 [D415](../diagram-index.md#d415); [D416](../diagram-index.md#d416)

 The coupons record the pivotal factors in each closure.

*End of proof.*

The partial closure is 

```latex
\begin{equation*}
\text{[D417]}=\frac1{d_m}\text{[D418]}.
\end{equation*}
```

 [D417](../diagram-index.md#d417); [D418](../diagram-index.md#d418)

 Closing the channel resolution gives $\sum_a\operatorname{tr}_j(e_a)=N=d_m^2$. Taking traces in [Equation 6A.5](../paper.md#eq-adjacent) gives 

```latex
\begin{equation*}
\operatorname{tr}_j(L_aR_b)=\frac{d_m}{N},\qquad
 \operatorname{tr}_j(L_aR_bL_c)=\delta_{a,c}\frac{d_m}{N}.
\end{equation*}
```


<a id="ai-statement-124"></a>


**Example 7F.2.** (Closing an order-two matrix unit) [Source](../source.tex#L5169); [PDF p. 49](../source.pdf#page=49).


Work over $\mathbb C$ with the canonical pivotal structure. Take $A=G_2$. For the matrix units, cyclicity contracts the same two trees: 

```latex
\begin{equation*}
\text{[D419]}=0,\qquad
 \text{[D420]}=\text{[D421]}=\sqrt2.
\end{equation*}
```

 [D419](../diagram-index.md#d419); [D420](../diagram-index.md#d420); [D421](../diagram-index.md#d421)

 Thus $\operatorname{tr}(M_{x,y})=\delta_{x,y}\sqrt2$. In particular a nonzero off-diagonal matrix unit can have both square and closure zero.

The four-strand operator in [Equation 6E.5](../paper.md#eq-ising-four-product) has trace $1/2$: its off-diagonal term contributes zero. On six strands, the maps in [Example 6F.2](../paper.md#ex-z2-six-unit) satisfy 

```latex
\operatorname{tr}(D_t)=1,\qquad \operatorname{tr}(V_t)=0,\qquad \operatorname{tr}(z_1)=\operatorname{tr}(z_a)=4.
```


<a id="ex-negative-loop"></a>


**Example 7F.3.** (The two loop normalizations) [Source](../source.tex#L5188); [PDF p. 50](../source.pdf#page=50).


Work over $\mathbb C$. Take $A=\langle g\mid g^3=1\rangle$, $\tau=-1/\sqrt3$ and the canonical pivotal choice $\rho=-1$. Then 

```latex
\text{[D422]}=-\sqrt3,\qquad
 \text{[D423]}=\sqrt3,\qquad
 \text{[D424]}=\frac1{\sqrt3}\text{[D425]}.
```

 [D422](../diagram-index.md#d422); [D423](../diagram-index.md#d423); [D424](../diagram-index.md#d424); [D425](../diagram-index.md#d425)

 Closing the last equality gives $1$, the quantum dimension of the $g$-channel. Resolving two straight strands gives $d_m^2=\sum_{a\in A}d_a=3$. The unit-cup rotation is $-i_1$, by [Proposition 7E.7](../paper.md#prop-cup-rotation). More generally, the canonical dimensions are 

```latex
d(m^{2r})=N^r,\qquad d(m^{2r+1})=N^r\sqrt N,
```

 as one easily sees.


<a id="section-7g"></a>

### 7G. Traces of Fourier operators

<!-- Source: source.tex line 5208; PDF page 50. -->


Divide the trace on $m^n$ by $d_m^n$ so that the identity has value $1$. In the ordered Fourier basis, this normalized trace is particularly simple.


<a id="prop-markov"></a>


**Proposition 7G.1.** (Trace of the ordered basis) [Source](../source.tex#L5214); [PDF p. 50](../source.pdf#page=50).


For $n\ge1$ put $T_n(f)=d_m^{-n}\operatorname{tr}_j(f)$ for $f\in\operatorname{End}(m^n)$. Then


<a id="eq-monomial-trace"></a>


```latex
\begin{equation}
T_n\bigl(u_1(x_1)\cdots u_{n-1}(x_{n-1})\bigr)
 =\prod_{i=1}^{n-1}\delta_{x_i,1}.
\end{equation}
```

 For $f\in\operatorname{End}(m^n)$ and $b\in A$,


<a id="eq-markov"></a>


```latex
\begin{equation}
T_{n+1}\bigl((f\otimes\operatorname{id}_m)e_b^{(n)}\bigr)=N^{-1}T_n(f).
\end{equation}
```


**Proof.**

Fourier-expand the last two-strand coupon and close its last strand: 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D426]}
 &=\sum_b\chi(x,b)\,\text{[D427]}\\[1ex]
 &=\frac1{d_m}\sum_b\chi(x,b)\text{[D428]}
 =d_m\delta_{x,1}\text{[D429]}.
\end{aligned}
\end{equation*}
```

 [D426](../diagram-index.md#d426); [D427](../diagram-index.md#d427); [D428](../diagram-index.md#d428); [D429](../diagram-index.md#d429)

 The penultimate equality uses [Lemma 7F.1](../paper.md#lem-channel-trace); the last uses character orthogonality and $d_m^2=N$. In an ordered monomial, every earlier coupon acts on the remaining strands, so it factors out of this partial closure. Remove strands from right to left. Each removal contributes $d_m\delta_{x_i,1}$, and the last loop contributes $d_m$. Division by $d_m^n$ proves [Equation 7G.2](../paper.md#eq-monomial-trace), including $n=1$.

For [Equation 7G.3](../paper.md#eq-markov), close the final strand of the last channel projector instead. Its bubble contributes $d_m^{-1}$, so the unnormalized closure is $d_m^{-1}\operatorname{tr}_j(f)$. Normalization gives $d_m^{-2}T_n(f)=N^{-1}T_n(f)$.

*End of proof.*

For example, the closure of $e_a^{(1)}e_b^{(2)}e_c^{(3)}$ is $N^{-1}$: in [Equation 6E.2](../paper.md#eq-four-sandwich), only $t=ac$ contributes to the trace, with coefficient $1/N$. For a general closed word in the $u_i(x)$, order the factors using [Equation 6C.3](../paper.md#eq-u-near) and then apply [Equation 7G.2](../paper.md#eq-monomial-trace).

<a id="ai-statement-127"></a>


**Example 7G.4.** (Closing an absorption comparison) [Source](../source.tex#L5257); [PDF p. 50](../source.pdf#page=50).


For arbitrary $s\in S$, [Lemma 6B.9](../paper.md#lem-absorption) gives 

```latex
\operatorname{Tr}_j^A\bigl(d_s^L(d_s^R)^{-1}\bigr)
 =\sum_{x\in A}\chi\big(\phi(s),x\big)^{-1}\operatorname{id}_e
 =N\delta_{\phi(s),e}\operatorname{id}_e.
```

 For $s=a\in A$, its scalar form in our local notation is 

```latex
\operatorname{tr}\bigl(d_a^L(d_a^R)^{-1}\bigr)
 =\sum_x\chi(a,x)^{-1}=N\delta_{a,1}.
```

 Over $\mathbb C$, for $A=\langle g\mid g^3=1\rangle$ and $\chi(g^j,g^k)=\zeta^{jk}$, where $\zeta=e^{2\pi i/3}$, the comparison for $a=g$ is $e_1+\zeta^2e_g+\zeta e_{g^2}$; its closure is zero.

<a id="ai-statement-128"></a>


**Example 7G.5.** (Closures of reduced words) [Source](../source.tex#L5275); [PDF p. 51](../source.pdf#page=51).


Work over $\mathbb C$ with the canonical pivotal structure. The commutator in [Equation 6B.8](../paper.md#eq-z3-commutator) is $\zeta\operatorname{id}_{m^3}$, so its closure is $3\sqrt3\,\zeta$. For $A=\mathbb Z/4\mathbb Z$ with the datum [Equation 4E.7](../paper.md#eq-z4), put $s=u_1(1)$ and $t=u_2(1)$ in additive group notation. Then 

```latex
st=-i\,ts,\qquad sts^{-1}t^{-1}=-i\operatorname{id}_{m^3},\qquad
 \operatorname{tr}(sts^{-1}t^{-1})=-8i.
```

 For the order-two group, [Example 7C.5](../paper.md#ex-z2-word) has closure $d_m^4=4$, whereas $\operatorname{tr}(s_1s_2s_3)=0$ by [Proposition 7G.1](../paper.md#prop-markov).


