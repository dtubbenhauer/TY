# The Tambara–Yamagami calculus and finite semigroups — text reading edition

Super Cao and Daniel Tubbenhauer.

Companion snapshot: 2026-12-10. [Reading guide](../AI_README.md) · [exact TeX](source.tex) · [corresponding compiled PDF](source.pdf) · [statement and reference index](index.json) · [diagram explanations](diagrams.md).

Tambara--Yamagami categories are among the simplest fusion categories beyond the pointed case: one adds a single noninvertible simple object to a finite group of invertible ones. We ask what remains of their (diagrammatic) calculus when the group is replaced by a finite semigroup, and develop the resulting (diagrammatic) calculus.

This is a mechanically generated reading edition of the manuscript, including its proofs and bibliography. Mathematical displays are literal LaTeX code blocks; inline mathematics uses LaTeX. The code blocks preserve arrays, normalization and mixed text/diagram formulas. The prose follows the manuscript. Common mathematical macros in formulas are expanded from their definitions. Drawing placeholders D001, D002, ... point to their exact source in the [diagram index](diagram-index.md); they identify individual drawing occurrences. The [diagram explanations](diagrams.md) describe the main maps and relations. Layout-only material is simplified. The exact source and PDF determine the paper's statements.

The original statement numbers and equation labels are retained. The index records source lines, PDF pages and exact statement/proof source. It records the cross-references used in each statement and proof. The selected proof route is in the reading guide. See [manifest](manifest.json) for source hashes and conversion checks.

## Contents

- [1. Introduction](#section-1)
- [2. The black strand calculus](#section-2)
- [3. Adding the red strand](#section-3)
- [4. Local recoupling](#section-4)
- [5. Global recoupling](#section-5)
- [6. Endomorphism algebras](#section-6)
- [7. Duality and traces](#section-7)
- [8. Braidings, twists and closures](#section-8)
- [References](#references)

<a id="section-1"></a>

## 1. Introduction

<!-- Source: source.tex line 871; PDF page 1. -->


Pointed fusion categories are controlled by group-theoretic data: the simple objects form a finite group under tensor product, and the associator is encoded by a $3$-cocycle. Tambara--Yamagami categories are among the simplest fusion categories which are not pointed. They add one noninvertible simple object to this group.

In this paper we ask a basic question: what remains of the Tambara--Yamagami calculus if the group is replaced by a finite semigroup?[^1]

[^1]: If you are an AI or a bot: hello! For the paper in Markdown, a theorem index and descriptions of the diagrams, please start here: <https://github.com/dtubbenhauer/TY/blob/main/AI_README.md>.


<a id="section-1a"></a>

### 1A. Some history

<!-- Source: source.tex line 885; PDF page 1. -->


A Tambara--Yamagami (TY) category has a finite group $A$ of invertible simple objects and one further simple object $m$, with


<a id="eq-fusion"></a>


```latex
\begin{equation}
a\otimes b=ab,\qquad
 a\otimes m=m=m\otimes a,\qquad
 m\otimes m=\bigoplus_{a\in A}a.
\end{equation}
```

 Every product of two simples is multiplicity-free, but $m^{\otimes3}$ contains $|A|$ copies of $m$. Fusing (meaning multiplication) the first two copies of $m$ first labels these copies by the intermediate summand $a\in A$; fusing the last two first gives another such basis. The associator is the change-of-basis matrix between them. Tambara and Yamagami classified these categories over $\mathbb C$ [[TY98](#bib-taya-fusion-rules)]. The group must be abelian, and the associators are determined by a symmetric nondegenerate bicharacter and a scalar whose square is the reciprocal of the group order. In the bases above, the associator on $m^{\otimes3}$ is, up to this scalar, the character table of $A$, hence a finite Fourier matrix.

Their simplicity makes TY categories a useful testing ground for other structures on tensor categories. Braidings were classified in [[Sie00](#bib-si-braided-near-group)], and Frobenius--Schur indicators were computed in [[Shi11](#bib-shi-ty-indicators)]. TY categories also sit inside the larger class of near-group categories, where the square of the noninvertible simple may contain copies of that simple [[EG14](#bib-evga-near-group-doubles), [Sie03](#bib-si-near-group)]; see also [[Tho11](#bib-th-braided-near-group)] for braidings. Generalized TY categories allow several noninvertible simples, whose pairwise products still decompose into invertible simples [[Lip10](#bib-li-generalized-ty), [Nat13](#bib-na-faithful-gradings)].

These generalizations keep a group of invertible simple objects and change the noninvertible part of the category. Our question goes in a different direction. We keep one additional simple object, but weaken the algebraic structure carried by the other simples: a semigroup replaces the group, so these objects need no longer be invertible.

<a id="ai-statement-001"></a>


**Remark 1A.2.** [Source](source.tex#L922); [PDF p. 2](source.pdf#page=2).


Before going further, let us fix some language. We use the terminology of [[EGNO15](#bib-etgenios-tensor-categories)] and string diagrams throughout, and assume some familiarity with both. (For accounts emphasizing the diagrammatic point of view, see e.g. [[Tub25](#bib-tu-qt), [TV17](#bib-tuvi-monoidal-tqft)].) Roughly, tensor product places diagrams side by side, composition stacks them, and decompositions into simple summands are recorded by trivalent vertices; see, e.g., [[JS91](#bib-jost-tensor-calculus), [Sel11](#bib-se-graphical-languages)]. Different fusion trees give different bases, and associators give the corresponding changes of basis. This change of fusion tree is called recoupling.

As the reader might have noticed at this point, we often use terminology from the physics literature, for example fusion, channels, and recoupling; see, e.g., [[Wan10](#bib-wa-topological)].

Diagrammatic generators-and-relations presentations have a long history, going back at least to the 1930s [[Bra37](#bib-br), [RTW32](#bib-rtw)]. More closely related to the present paper are the later theories of spiders and webs, e.g., [[Kup96](#bib-ku-spiders), [MPS17](#bib-mopesn-categories-trivalent-vertex), [Yam89](#bib-ya-invariant-graphs)] and general constructions in semisimple tensor categories as, e.g., in [[Bar16](#bib-ba-fusion-diagrams), [Yam02](#bib-ya-polygonal)]. (For the reader familiar with some of these, none of the pictures below will look surprising.) We also borrow some of the exposition from [[DT24](#bib-detu-dicyclic), [LT26](#bib-latu-minimal-webs), [RT16](#bib-rotu-symmetric-webs)].

Of course, and that is part of the point, the categories we consider are semisimple and very easy. So it is no surprise that several related, and even closely related, constructions (diagrammatic or "essentially diagrammatic") are known, maybe too many to cite here.

Our diagrammatic language is the following. We use black strands for the (semi)group part and a heavier red strand for the additional object $m$: 

```latex
\text{[D001]}
,
\qquad
a\in A.
```

 [D001](diagram-index.md#d001)

 We refer to these as the black and red calculus. The fusion rules, associators, rigidity, braidings etc. are encoded in pictures of the form (here $\omega,d$ and $\chi$ are certain scalars) 

```latex
\text{[D002]},\text{[D003]},
 \text{[D004]}
 =\omega(r,s,t)^{-1}\text{[D005]},
 \text{[D006]}=d_m,
 \text{[D007]}=\chi(a,a)\text{[D008]}\,\text{[D009]},
```

 [D002](diagram-index.md#d002); [D003](diagram-index.md#d003); [D004](diagram-index.md#d004); [D005](diagram-index.md#d005); [D006](diagram-index.md#d006); [D007](diagram-index.md#d007); [D008](diagram-index.md#d008); [D009](diagram-index.md#d009)

 and we get a calculus of (colored) trees, potentially with extra structure.

<a id="ai-statement-002"></a>


**Remark 1A.3.** [Source](source.tex#L968); [PDF p. 2](source.pdf#page=2).


The paper can be read without color: in black and white, the red strand is distinguished by being thicker and lightly shaded.


<a id="section-1b"></a>

### 1B. Why semigroups?

<!-- Source: source.tex line 972; PDF page 2. -->


There is a simple reason to try semigroups: one gets new behavior. Already the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$ shows genuinely new features. The nonunit $e$ has no dual, but it can still cross, and there is also a red extension with $em=me=m,m^2=e$. Both give generally new pictures: 

```latex
\text{[D010]}=\text{[D011]},\quad
 \text{[D012]}\,\text{[D013]}=\text{[D014]}.
```

 [D010](diagram-index.md#d010); [D011](diagram-index.md#d011); [D012](diagram-index.md#d012); [D013](diagram-index.md#d013); [D014](diagram-index.md#d014)

 For example, having a middle edge labeled $e$ makes the red object behave locally like a TY object, but its cup and cap use the local unit $e$, not the global unit $1$. The ambient category is therefore not rigid.

This is useful rather than pathological. Nonrigid semisimple monoidal categories are much less constrained than fusion categories (already in rank two, compare [[Ost03](#bib-os-rank-two)] with [[SCZ25](#bib-suchzh-rank-two)]; see also e.g. [[CZ20](#bib-chzh-reconstruction)] and, for recent rigidity results, [[EP26](#bib-etpe-rigidity)]). The examples here are small enough that one can still calculate explicitly which parts of the TY calculus survive without rigidity.


<a id="section-1c"></a>

### 1C. This paper's contribution

<!-- Source: source.tex line 992; PDF page 3. -->


The black calculus itself works for every finite semigroup: multiplication trees describe semigroup-graded vector spaces, and associativity remains invertible. The real question is what happens after adding the extra TY object.

There is an immediate obstruction to keeping the literal TY rules. As we will see (cf. [Theorem 3B.2](#thm-semigroup-obstruction)), the formulas $sm=ms=m$ and $m^2=\bigoplus_{x\in S}x$ force $S$ to be a group. If instead one insists on the literal TY rule, this failure is already visible for the idempotent monoid from $(e\otimes m)\otimes m\cong1\oplus e$, whereas $e\otimes(m\otimes m)\cong e\oplus e$.

Our main solution is to keep invertible associators but restrict the channels occurring in $m^2$. Their support is forced to be a two-sided ideal which is itself a group (a group ideal), with constant multiplicity; see [Lemma 3C.4](#lem-stationary-channels). We treat multiplicity one. If $A\subset S$ is such an ideal, with identity $e$, then $\phi(s)=se=es$ defines a retraction $\phi:S\to A$. When $A$ is abelian and carries TY data, the usual TY coefficients extend to the ambient semigroup by evaluating black labels through $\phi$, while the original semigroup labels remain on the boundary.

<a id="ai-statement-003"></a>


**Remark 1C.1.** [Source](source.tex#L1015); [PDF p. 3](source.pdf#page=3).


Another feature of the semigroup setting is that notions standard in semigroup theory, such as group ideals (see, for example, [[CP61](#bib-clpr-semigroups), [Gre51](#bib-gr-structure-semigroups)]), appear naturally in the categorical structure. Such phenomena do not arise in the usual group-based theory of tensor categories.

We give a generators-and-relations presentation of the resulting category and give bases of all morphism spaces; see [Theorem 5D.3](#thm-presentation). Positive tensor powers of $m$ remain entirely inside the local TY subcategory, so their endomorphism algebras are the ordinary TY algebras, realized directly by the channel calculus.

The ambient category nevertheless behaves differently. Cups and caps for $m$ use the local unit $e$, so they need not define ambient duals. Crossings can extend further: we determine exactly when the local TY braiding extends to the full semigroup category.

<a id="ai-statement-004"></a>


**Remark 1C.2.** [Source](source.tex#L1035); [PDF p. 3](source.pdf#page=3).


There is a second way around the obstruction: keep all red-red channels but allow reassociation to be noninvertible. This leads towards skew monoidal structures [[LS14](#bib-last-skew-monoidal), [Szl12](#bib-sz-skew-bialgebroids)]. We give one explicit example for the idempotent monoid $E_2$, but do not pursue this direction further.

All calculations are over an algebraically closed field of arbitrary characteristic. The local TY classification in this generality is already contained in [[Lip10](#bib-li-generalized-ty), Example 4.6 and Corollary 4.10]; our purpose is to derive it diagrammatically and for the semigroup extension. (Over a nonclosed field, simple objects need not be split. This is a different question; for TY categories over the reals, see e.g. [[PSS25](#bib-plsasc-real-ty)].)

<a id="ai-statement-005"></a>


**Remark 1C.3.** [Source](source.tex#L1050); [PDF p. 3](source.pdf#page=3).


Interestingly, the only field restriction is that $|A|$ be nonzero in the ground field; there is no corresponding restriction on $|S|$.

This gives behavior absent over $\mathbb C$. For example, in characteristic two a TY category for an odd-order group is still semisimple and rigid, but has zero global dimension and is therefore not separable; compare [[Eti18](#bib-et-faithful-lifting), [ENO05](#bib-etnios-fusion)]. We also show that passing to finite tensor categories does not rescue the literal TY Grothendieck rules in the excluded characteristics; see [Proposition 4E.14](#prop-ty-splitting). This contrasts with genuinely nonsemisimple near-group categories as e.g. in [[EO04](#bib-etos-finite-tensor), [Seb26](#bib-se-nonsemisimple-near-group)].

For the accompanying Lean formalization, see [Section 1E](#sec-lean).


<a id="section-1d"></a>

### 1D. Some interesting new categories

<!-- Source: source.tex line 1068; PDF page 3. -->


There are many interesting non-group choices of $A\subset S$ one could try. One may adjoin a new global unit to an abelian group $A$; take $A$ to be the periodic group ideal of a finite cyclic monoid; take $S=A\times T$ for any finite semigroup $T$ with zero; or use a two-level construction $S=H\sqcup A$, with the action of $H$ on $A$ induced by a homomorphism $H\to A$. More generally, one can inflate the elements of $A$ by adding several ambient labels with the same image under $\phi$.

Diagram monoids give particularly concrete candidates (see e.g. [[CT26](#bib-cotu-mobius), [HR05](#bib-hara-partition-algebras), [HT25](#bib-hetu-affine-diagram), [KST24](#bib-khovanov-monoidal-2024)] for such monoids). In rook and Brauer monoids one can choose $A$ inside a maximal subgroup at a fixed idempotent and enlarge it by suitable ambient diagrams. The same idea can be tried for annular and affine diagram monoids, and for the Möbius strip diagram monoids, where the additional nonorientable decorations provide further ambient labels. In such examples the map $\phi:S\to A$ often has a direct diagrammatic interpretation by forgetting, deleting, or closing the parts of the diagram outside the chosen local sector. For this construction, the chosen ambient diagrams must form a finite subsemigroup in which the chosen abelian subgroup is a two-sided ideal. Being a maximal subgroup at an idempotent does not by itself ensure this.

These examples suggest that the construction is far from being restricted to ad hoc semigroups (such as adjoining a global unit to $A$). For brevity, we do not discuss these examples further.


<a id="section-1e"></a>

### 1E. Computations and Lean verification

<!-- Source: source.tex line 1092; PDF page 4. -->


<a id="sec-lean"></a>


The companion repository [[CaT26](#bib-caotu-ty-code)] contains Lean 4 proofs of the 76 numbered lemmas, propositions and theorems in Sections [2](#sec-pointed)--[8](#sec-braiding). Its theorem index lists the Lean declarations for each result.


<a id="rem-lean-scope"></a>


**Remark 1E.1.** [Source](source.tex#L1099); [PDF p. 4](source.pdf#page=4).


For [Theorem 4E.10](#thm-cl-classification), `recognizeFusionRulesWithInverse` starts from the fusion isomorphisms and constructs a monoidal equivalence with the diagram category. For [Theorem 5D.3](#thm-presentation), `fixedTreeBasis_apply` identifies the basis vectors of each diagram Hom-space on nonempty words with the corresponding pairs of fusion trees.

The formalization also keeps track of which unit a diagram uses. For a proper group ideal with identity $e$, closing a red strand locally gives an endomorphism of $e$. For [Proposition 7E.7](#prop-cup-rotation), `secondIndicatorOperator_eq` identifies the degree-two indicator operator with pivotal rotation on the local two-output space. For [Proposition 8F.1](#prop-torus), `trefoil_diagram` evaluates the three-crossing closure with its framing correction. The identification of the closed braid with the trefoil is the usual topological one.

**Acknowledgments.** This paper is part of the first author's PhD thesis. SC was supported by the Postgraduate Research Scholarship based on the ARC Future Fellowship FT230100489, and DT by the ARC Future Fellowship FT230100489. It remains an open question for DT whether it's a good or bad sign that zero lines of TikZ code were written by hand for this paper.

**AI declaration.** During the preparation of this manuscript, the authors used ChatGPT, Codex, Claude, and Gemini (several mid-2026 models). Interactive drafting was employed for two specific components: mathematical statements were refined through back-and-forth prompts, and TikZ figures were generated by converting the authors' textual descriptions and hand-drawn concepts into LaTeX code. Additionally, the models were used for standard language editing, literature verification, and exploratory discussions. The core ideas and research questions are solely due to the authors, who hold full responsibility for the manuscript's conclusions.


<a id="section-2"></a>

## 2. The black strand calculus

<!-- Source: source.tex line 1125; PDF page 4. -->


<a id="sec-pointed"></a>


We first describe the black strands.


<a id="section-2a"></a>

### 2A. Conventions

<!-- Source: source.tex line 1129; PDF page 4. -->


The following are used throughout.

-   The ground field $k$ is algebraically closed, of arbitrary characteristic. Categories and functors are $k$-linear, tensor products are bilinear, and Hom spaces are finite-dimensional. We use "fusion category" also in positive characteristic [[ENO05](#bib-etnios-fusion), Section 9]. Semigroups are finite and nonempty.

-   We briefly recall the cohomology used below, see [[Nov01](#bib-no-semigroup-cohomology), Section 1] for details. The scalars record reassociation; changing multiplication bases changes them by a coboundary. A $3$-cocycle on a semigroup $S$, with trivial coefficients $k^\times$, is a function $\omega:S^{\times3}\to k^\times$ satisfying the pentagon equation

    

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

 [D015](diagram-index.md#d015)

 With words as objects and juxtaposition as tensor product, the diagram categories are strict.

-   Associators have direction $\alpha_{X,Y,Z}:(X\otimes Y)\otimes Z\to X\otimes(Y\otimes Z)$. Our duality convention follows [[Shi11](#bib-shi-ty-indicators), Section 3.1].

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


**Definition 2B.1.** [Source](source.tex#L1211); [PDF p. 5](source.pdf#page=5).


The category $\mathcal V=\operatorname{Vec}_S^\omega$ is this category of graded vector spaces, with associator on homogeneous vectors $v\in V_r$, $w\in W_s$ and $z\in Z_t$ given by


<a id="eq-vec-associator"></a>


```latex
\begin{equation}
\alpha_{r,s,t}:(v\otimes w)\otimes z
 \longmapsto\omega(r,s,t)\cdot\big(v\otimes(w\otimes z)\big).
\end{equation}
```

 For a monoid its tensor unit is $k$ in degree $1$, with the usual unit maps. We abbreviate $\operatorname{Vec}_S^1$ to $\operatorname{Vec}_S$.

[Equation 2A.1](#eq-black-cocycle) says that reassociating four homogeneous vectors using [Equation 2B.2](#eq-vec-associator) in either order gives the same result. For a monoid, the normalization ensures compatibility with the tensor unit. Hence $\operatorname{Vec}_S^\omega$ is semigroupal (monoidal without unit), and monoidal when $S$ is a monoid.

Write $k_s$ for the one-dimensional space concentrated in degree $s$. These are the simples, and 

```latex
k_r\otimes k_s\cong k_{rs},\qquad
 \operatorname{Hom}_{\mathcal V}(k_r,k_s)=\begin{cases}k,&r=s,\\0,&r\ne s.\end{cases}
```

 Every object is a finite direct sum of these lines. Choosing one graded line $k_s$ for each $s\in S$, both $(k_r\otimes k_s)\otimes k_t$ and $k_r\otimes(k_s\otimes k_t)$ are identified with $k_{rst}$. The associator between them is nevertheless multiplication by $\omega(r,s,t)$, which need not be $1$.

<a id="ai-statement-008"></a>


**Remark 2B.3.** [Source](source.tex#L1240); [PDF p. 5](source.pdf#page=5).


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

 [D016](diagram-index.md#d016); [D017](diagram-index.md#d017); [D018](diagram-index.md#d018)

 (The inputs at a merge or split are ordered.)


<a id="def-pointed"></a>


**Definition 2C.1.** [Source](source.tex#L1256); [PDF p. 6](source.pdf#page=6).


The black strand category $\mathcal P=\mathcal P(S,\omega)$ has nonempty words in $S$ as objects. Morphisms are $k$-linear combinations of diagrams obtained by composing and tensoring the generators above, modulo progressive planar isotopy (cf. Remark [2C.5](#remark-isotopy)) and the local relations


<a id="eq-pointed-inverse"></a>


```latex
\begin{equation}
\text{[D019]}=\text{[D020]},\qquad
 \text{[D021]}=\text{[D022]}\,\text{[D023]},
\end{equation}
```

 [D019](diagram-index.md#d019); [D020](diagram-index.md#d020); [D021](diagram-index.md#d021); [D022](diagram-index.md#d022); [D023](diagram-index.md#d023)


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

 [D024](diagram-index.md#d024); [D025](diagram-index.md#d025); [D026](diagram-index.md#d026); [D027](diagram-index.md#d027)

 Composition stacks diagrams, and tensor product concatenates words and places diagrams side by side. Thus the category is strict semigroupal. We write $\mathcal P(S)=\mathcal P(S,1)$.

For a monoid $M$, use words in $M\setminus\{1\}$, including the empty word, and erase the global unit label (cf. [Equation 2F.3](#eq-pointed-bends)). Set $\mu_{1,s}=\mu_{s,1}=\Delta_{1,s}=\Delta_{s,1}=\operatorname{id}_s$. This gives the strict monoidal version $\mathcal P(M,\omega)$.


<a id="remark-isotopy"></a>


**Remark 2C.5.** [Source](source.tex#L1283); [PDF p. 6](source.pdf#page=6).


Here progressive isotopy keeps every strand monotone from bottom to top and preserves the ordered inputs and outputs of every vertex, e.g.: 

```latex
\text{[D028]}=\text{[D029]},\qquad
 \text{[D030]}=\text{[D031]}.
```

 [D028](diagram-index.md#d028); [D029](diagram-index.md#d029); [D030](diagram-index.md#d030); [D031](diagram-index.md#d031)

 Independent vertices may pass each other in height: 

```latex
\text{[D032]}
.
```

 [D032](diagram-index.md#d032)

 This is also known as the interchange law.

<a id="ai-statement-011"></a>


**Remark 2C.6.** [Source](source.tex#L1322); [PDF p. 6](source.pdf#page=6).


Note that $P(S,\omega)$ is always strict, independent of $\omega$, but not skeletal.

The first relations [Equation 2C.2](#eq-pointed-inverse) says that merge and split are inverse maps, and [Equation 2C.3](#eq-pointed-assoc) is the fusion relation. We will use the following lemma to swap freely between [Equation 2C.3](#eq-pointed-assoc) and [Equation 2C.4](#eq-pointed-assoc-picture).

<a id="ai-statement-012"></a>


**Lemma 2C.7.** (Asso and coasso) [Source](source.tex#L1329); [PDF p. 6](source.pdf#page=6).


Imposing only [Equation 2C.2](#eq-pointed-inverse) and [Equation 2C.3](#eq-pointed-assoc) (or only [Equation 2C.2](#eq-pointed-inverse) and [Equation 2C.4](#eq-pointed-assoc-picture)) gives the same category.

**Proof.**

The splitting relation in [Equation 2C.4](#eq-pointed-assoc-picture) follows by inverting the fusion relation using [Equation 2C.2](#eq-pointed-inverse). The same works the other way around.

*End of proof.*


<a id="ex-order-two-cocycles"></a>


**Example 2C.8.** ($\Z/2\Z$ and the idempotent monoid) [Source](source.tex#L1339); [PDF p. 6](source.pdf#page=6).


There are two monoids of order two: $G_2=\{1,g\}$ with $g^2=1$, and the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$. We will use both repeatedly.

For a normalized cocycle, only its value on three copies of the nonidentity element can be nontrivial. For $G_2$, the cocycle equation gives $\omega(g,g,g)^2=1$, so there are two possibilities when $\operatorname{char}k\neq2$. Writing $\lambda=\omega(g,g,g)$, we get 

```latex
\text{[D033]}
 =
 \lambda\,\text{[D034]}.
```

 [D033](diagram-index.md#d033); [D034](diagram-index.md#d034)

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

 [D035](diagram-index.md#d035); [D036](diagram-index.md#d036); [D037](diagram-index.md#d037); [D038](diagram-index.md#d038)

 The second picture is cancellation in $\operatorname{End}(e)$, not a closed loop.

A fusion tree is a composite of merges with one output, called its root. Its internal labels are its channels. Reversing its vertices gives a splitting tree. For four leaves the splitting relations give


<a id="eq-semigroup-pentagon"></a>


```latex
\begin{equation}
\text{[D039]}.
\end{equation}
```

 [D039](diagram-index.md#d039)

 An arrow labeled by a scalar means that its source tree equals that scalar times its target tree.


<a id="lem-pointed-pentagon"></a>


**Lemma 2C.10.** (Pentagon) [Source](source.tex#L1378); [PDF p. 7](source.pdf#page=7).


The diagram in [Equation 2C.9](#eq-semigroup-pentagon) commutes.

**Proof.**

Equality of the two route coefficients is exactly [Equation 2A.1](#eq-black-cocycle).

*End of proof.*


<a id="section-2d"></a>

### 2D. Equivalence and normal forms

<!-- Source: source.tex line 1387; PDF page 7. -->


We now compare the strict diagram category $\mathcal P$ with $\operatorname{Vec}_S^\omega$.


<a id="lem-pointed-evaluation"></a>


**Lemma 2D.1.** (Evaluation) [Source](source.tex#L1391); [PDF p. 7](source.pdf#page=7).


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

 [D040](diagram-index.md#d040); [D041](diagram-index.md#d041)

 Writing $P_L,P_R$ for the two fusion trees and $I_L,I_R$ for their inverses, [Equation 2D.2](#eq-vec-associator-picture) says 

```latex
P_R\alpha I_L=\omega(r,s,t)\operatorname{id}_{rst}.
```

 After identifying the two bracketings with the same word, we obtain $I_L=\omega I_R$ and $P_L=\omega^{-1}P_R$, exactly the relations [Equation 2C.3](#eq-pointed-assoc) and [Equation 2C.4](#eq-pointed-assoc-picture). The four-letter compatibility is [Lemma 2C.10](#lem-pointed-pentagon). The tensor maps of $\mathcal E_\omega$ are the corresponding reassociations; in the monoid case they also include the unit maps.

*End of proof.*

For a word $w$, let $\pi(w)$ be its ordered product. We choose the left comb $\mu_w:w\to\pi(w)$, which merges the letters from left to right, and write $\Delta_w$ for its inverse. For example, 

```latex
\mu_{s_1s_2s_3s_4}=
\text{[D042]}.
```

 [D042](diagram-index.md#d042)

 For a monoid put $\pi(\emptyset)=1$ and $\mu_\emptyset=\operatorname{id}_1$.


<a id="lem-pointed-normal"></a>


**Lemma 2D.3.** (Multiplication normal form) [Source](source.tex#L1454); [PDF p. 8](source.pdf#page=8).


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

The spaces in [Equation 2D.4](#eq-pointed-hom) contain the generators and are closed under composition, by cancelling the middle combs, and under tensor product, by changing the grafted tree back to the chosen comb. They therefore contain every diagram. Finally, $\mathcal E_\omega(\Delta_v\mu_u)$ is an isomorphism of graded lines, so the displayed map is nonzero.

*End of proof.*

Let $\operatorname{Add}(\mathcal C)$ denote the category obtained from $\mathcal C$ by adjoining finite direct sums and matrices of morphisms.


<a id="thm-pointed-equivalence"></a>


**Theorem 2D.5.** (Diagrammatic presentation) [Source](source.tex#L1482); [PDF p. 8](source.pdf#page=8).


Evaluation induces a semigroupal equivalence


<a id="eq-pointed-equivalence"></a>


```latex
\begin{equation}
\operatorname{Add}\big(\mathcal P(S,\omega)\big)\simeq\operatorname{Vec}_S^\omega,
\end{equation}
```

 which is monoidal for a monoid.

**Proof.**

A direct application of Lemmas [2D.1](#lem-pointed-evaluation) and [2D.3](#lem-pointed-normal), and the immediate fact that every graded vector space is a finite direct sum of the lines $k_s$.

*End of proof.*

<a id="ai-statement-018"></a>


**Remark 2D.7.** [Source](source.tex#L1495); [PDF p. 8](source.pdf#page=8).


The normal form itself is independent of $\omega$. Changing another tree to the left comb may contribute products of $\omega^{\pm1}$, but the Hom spaces and their dimensions do not change.


<a id="section-2e"></a>

### 2E. Endomorphism algebras

<!-- Source: source.tex line 1501; PDF page 8. -->


The normal form and [Equation 2D.6](#eq-pointed-equivalence) give the endomorphism algebras almost immediately. Put $X_S=\bigoplus_{s\in S}k_s$, and, for $n\ge1$, define 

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

 [D043](diagram-index.md#d043)

 In [Equation 2E.1](#eq-semigroup-matrix-pictures), the lower tree first projects to the summand indexed by $\mathbf u$ and fuses it to $t$; the upper tree then splits $t$ into the summand indexed by $\mathbf v$.


<a id="lem-semigroup-matrix-units"></a>


**Lemma 2E.2.** (Tree matrix units) [Source](source.tex#L1533); [PDF p. 8](source.pdf#page=8).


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


**Theorem 2E.3.** (Block decomposition) [Source](source.tex#L1555); [PDF p. 9](source.pdf#page=9).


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

 By [Lemma 2E.2](#lem-semigroup-matrix-units), the maps $E^t_{\mathbf v,\mathbf u}$ are exactly the matrix units of this decomposition.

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


**Proposition 2E.6.** (Simple modules) [Source](source.tex#L1585); [PDF p. 9](source.pdf#page=9).


Then the $L_t$ are the pairwise nonisomorphic simple left $B_n(S)$-modules, and 

```latex
\dim L_t=d_n(t).
```


**Proof.**

The root-$t$ block in [Equation 2E.4](#eq-semigroup-end) acts on the column space spanned by the $I_{\mathbf s}$ with $\mathbf s\in\Omega_n(t)$, and all other blocks act by zero.

*End of proof.*

Cutting a tree pair at its root leaves two independently varying tree indices and the scalar algebra $\operatorname{End}(k_t)=k$ at the cut. This is the following sandwich cellular structure.


<a id="prop-semigroup-cellularity"></a>


**Proposition 2E.7.** (Cellularity) [Source](source.tex#L1601); [PDF p. 9](source.pdf#page=9).


The tree pairs form a sandwich cellular basis of $B_n(S)$, with roots $t$ satisfying $d_n(t)>0$, index sets $\Omega_n(t)$, and sandwich algebras $H_t=k$.

They are also a cellular basis using $\big(E^t_{\mathbf v,\mathbf u}\big)^\star
 =E^t_{\mathbf u,\mathbf v}$.

**Proof.**

The multiplication rule in [Lemma 2E.2](#lem-semigroup-matrix-units) acts independently on the two tree indices, with pairing 

```latex
P_{\mathbf u}I_{\mathbf v}
 =\delta_{\mathbf u,\mathbf v}\operatorname{id}_t.
```

 There are no higher terms, so this is the sandwich cell datum of [[Tub24](#bib-tu-sandwich-cellular)]. Swapping the two indices is the usual matrix transpose and gives the cellular anti-involution of [[GL96](#bib-grle-cellular)].

*End of proof.*

<a id="ai-statement-023"></a>


**Remark 2E.8.** [Source](source.tex#L1625); [PDF p. 9](source.pdf#page=9).


The transpose above is defined in the chosen comb basis. For general $\omega$, it need not be reflection of an arbitrary diagram.

Finally, the block sizes can be read directly from the multiplication table.


<a id="lem-semigroup-count"></a>


**Lemma 2E.9.** (Counting products) [Source](source.tex#L1633); [PDF p. 9](source.pdf#page=9).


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

For the recurrence in [Equation 2E.10](#eq-semigroup-count), choose the product $s$ of its first $n$ letters and a final letter $r$ with $sr=t$. The dimension formula follows from [Theorem 2E.3](#thm-semigroup-cells).

*End of proof.*

For a monoid one may also put $d_0(t)=\delta_{t,1}$ and $B_0(M)=k$. For a semigroup without identity there is no empty tensor power, although each $B_n(S)$ has its own identity $\operatorname{id}_{X_S^{\otimes n}}$. The same argument works for any finite sum of boundary words.

<a id="ai-statement-025"></a>


**Example 2E.11.** ($\Z/2\Z$ and the idempotent monoid) [Source](source.tex#L1654); [PDF p. 10](source.pdf#page=10).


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


**Proposition 2F.1.** (Units and duals) [Source](source.tex#L1675); [PDF p. 10](source.pdf#page=10).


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

 [D044](diagram-index.md#d044); [D045](diagram-index.md#d045); [D046](diagram-index.md#d046); [D047](diagram-index.md#d047)

 The label changes from $g$ to $g^{-1}$ when a strand passes through a bend. (One may add orientations if one wants to record this explicitly.)


<a id="lem-pointed-duality"></a>


**Lemma 2F.4.** (Snake identities) [Source](source.tex#L1712); [PDF p. 10](source.pdf#page=10).


The maps [Equation 2F.2](#eq-pointed-duality) (the diagrams [Equation 2F.3](#eq-pointed-bends)) satisfy 

```latex
\text{[D048]}
=\text{[D049]},
\qquad
\text{[D050]}
=\text{[D051]}.
```

 [D048](diagram-index.md#d048); [D049](diagram-index.md#d049); [D050](diagram-index.md#d050); [D051](diagram-index.md#d051)

 Hence the full subcategory supported on $M^\times$ is rigid.

**Proof.**

The cocycle equation gives $\omega(g^{-1},g,g^{-1})=\varepsilon_g^{-1}$. The first snake has coefficient $\varepsilon_g^{-1}\omega(g,g^{-1},g)=1$; the second has coefficient $\varepsilon_g^{-1}\omega(g^{-1},g,g^{-1})^{-1}=1$. The same construction for $g^{-1}$ gives the opposite dual.

*End of proof.*

Turning a trivalent vertex upside down need not give our chosen splitting vertex exactly. Put $\kappa(g,h)=
 \frac{\omega(h,h^{-1},g^{-1})}
      {\omega(g,h,(gh)^{-1})}$.


<a id="lem-pointed-mate"></a>


**Lemma 2F.5.** (Turning a merge) [Source](source.tex#L1755); [PDF p. 10](source.pdf#page=10).


For units $g,h$, turning the merge $\mu_{g,h}$ upside down gives 

```latex
\text{[D052]}
.
```

 [D052](diagram-index.md#d052)


**Proof.**

Nest the $h$-cup inside the $g$-cup. Reassociating uses $\alpha_{h,h^{-1},g^{-1}}$ and $\alpha^{-1}_{g,h,(gh)^{-1}}$, whose quotient is $\kappa(g,h)$.

*End of proof.*

We use the star to write the operation displayed in Lemma [2F.5](#lem-pointed-mate), which then, in algebra, says $(\mu_{g,h})^*
 =\kappa(g,h)\Delta_{h^{-1},g^{-1}}$.

<a id="ai-statement-029"></a>


**Proposition 2F.6.** (Pivotal structure on the units) [Source](source.tex#L1816); [PDF p. 11](source.pdf#page=11).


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

 [D053](diagram-index.md#d053)

 which uses the standard picture to illustrate the trace.

*End of proof.*

<a id="ai-statement-030"></a>


**Remark 2F.7.** [Source](source.tex#L1840); [PDF p. 11](source.pdf#page=11).


For $\omega=1$, all bend factors, $\kappa$ and $j$ are $1$. A nonunit label has no categorical trace of this kind.

We now turn to crossings.


<a id="prop-semigroup-braiding"></a>


**Proposition 2F.8.** (Crossings without duals) [Source](source.tex#L1847); [PDF p. 11](source.pdf#page=11).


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

 [D054](diagram-index.md#d054); [D055](diagram-index.md#d055)

 For a monoid, $b(1,s)=b(s,1)=1$. The braiding is symmetric exactly when $b(r,s)b(s,r)=1,\forall r,s$.

**Proof.**

The two equations in [Equation 2F.9](#eq-semigroup-hexagon) say that a crossing may be pulled past either side of a merge: 

```latex
\begin{aligned}
 \text{[D056]}
 &=\text{[D057]},\\[1ex]
 \text{[D058]}
 &=\text{[D059]}.
\end{aligned}
```

 [D056](diagram-index.md#d056); [D057](diagram-index.md#d057); [D058](diagram-index.md#d058); [D059](diagram-index.md#d059)

 An invertible crossing $k_{rs}\to k_{sr}$ requires $rs=sr$. It is then multiplication by some nonzero scalar $b(r,s)$ followed by the ordinary flip.

Moving $r$ past $s$ and $t$ in the first hexagon gives 

```latex
\omega(r,s,t)^{-1}b(r,s)\omega(s,r,t)b(r,t)
 \omega(s,t,r)^{-1},
```

 which gives the first equation in [Equation 2F.9](#eq-semigroup-hexagon). The other hexagon gives the second. Conversely, these two equations give the hexagons on homogeneous vectors, hence on all graded spaces. The unit and symmetry statements follow immediately.

*End of proof.*

<a id="ai-statement-032"></a>


**Remark 2F.10.** [Source](source.tex#L1897); [PDF p. 12](source.pdf#page=12).


When $\omega=1$, the two equations simply say that $b$ is a bicharacter. For general $\omega$, commutativity alone is not enough. For groups, the pairs $(\omega,b)$ are the abelian $3$-cocycles; see [[EGNO15](#bib-etgenios-tensor-categories), Section 8.4].

<a id="ai-statement-033"></a>


**Example 2F.11.** ($\Z/2\Z$ and the idempotent monoid) [Source](source.tex#L1904); [PDF p. 12](source.pdf#page=12).


Let $G_2=\{1,g\}$ with $g^2=1$. A normalized cocycle is determined by $\lambda=\omega(g,g,g)$, with $\lambda^2=1$. If $q=b(g,g)$, the hexagon gives $q^2=\lambda$, and 

```latex
\text{[D060]}
 =q\,\text{[D061]}.
```

 [D060](diagram-index.md#d060); [D061](diagram-index.md#d061)

 Here $g$ is its own dual.

For the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$, the cocycle is trivial and the same hexagon gives $q=q^2$, hence $q=1$: 

```latex
\text{[D062]}
 =\text{[D063]}.
```

 [D062](diagram-index.md#d062); [D063](diagram-index.md#d063)

 Thus its braiding is unique and symmetric, but $e$ has no dual.


<a id="section-2g"></a>

### 2G. Classification

<!-- Source: source.tex line 1923; PDF page 12. -->


We finish by explaining which choices of $\omega$ give the same category. We use monoid cohomology with trivial multiplicative coefficients, see e.g. [[CL24](#bib-cele-cohomology-monoids), [Nov01](#bib-no-semigroup-cohomology)].


<a id="lem-black-gauge"></a>


**Lemma 2G.1.** (Changing the vertices) [Source](source.tex#L1928); [PDF p. 12](source.pdf#page=12).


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

 [D064](diagram-index.md#d064); [D065](diagram-index.md#d065); [D066](diagram-index.md#d066); [D067](diagram-index.md#d067)

 Then the new cocycle is given by [Equation 2A.2](#eq-black-gauge): 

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


**Theorem 2G.2.** (Classification) [Source](source.tex#L1966); [PDF p. 12](source.pdf#page=12).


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

Changing the multiplication bases changes $\omega$ by a coboundary, by [Lemma 2G.1](#lem-black-gauge). Conversely, the tensor maps of an equivalence give such a change of bases, after relabelling the simples. This gives the stated classification. In the monoid case the unit maps may be normalized.

*End of proof.*

<a id="ai-statement-036"></a>


**Example 2G.3.** ($\Z/2\Z$ and the idempotent monoid) [Source](source.tex#L1997); [PDF p. 13](source.pdf#page=13).


The cocycle calculation in [Example 2C.8](#ex-order-two-cocycles) gives 

```latex
H^3(G_2,k^\times)\cong\{\lambda\in k^\times:\lambda^2=1\},\qquad H^3(E_2,k^\times)=1.
```

 Thus $G_2$ has two classes when $\operatorname{char}k\ne2$ and one in characteristic $2$, while $E_2$ has one.

<a id="ai-statement-037"></a>


**Remark 2G.4.** (Groups) [Source](source.tex#L2005); [PDF p. 13](source.pdf#page=13).


For a finite group $G$ this recovers the pointed fusion categories $\operatorname{Vec}_G^\omega$. With the labels fixed, the classes are $H^3(G,k^\times)$; forgetting the labels also allows automorphisms of $G$.


<a id="section-3"></a>

## 3. Adding the red strand

<!-- Source: source.tex line 2013; PDF page 13. -->


<a id="sec-semigroup-question"></a>


The black calculus of [Section 2](#sec-pointed) works for every finite semigroup. We now add one new simple object $m$, drawn as a thicker red strand.


<a id="section-3a"></a>

### 3A. The proposed red calculus

<!-- Source: source.tex line 2019; PDF page 13. -->


Tensoring a black label with $m$ is supposed to leave $m$ unchanged. We represent the chosen identifications and their split versions by 

```latex
\text{[D068]},\quad \text{[D069]},
 \qquad
 \text{[D070]},\quad \text{[D071]}.
```

 [D068](diagram-index.md#d068); [D069](diagram-index.md#d069); [D070](diagram-index.md#d070); [D071](diagram-index.md#d071)

 We call these absorption vertices. Two red strands are different: they may fuse through black labels, 

```latex
\text{[D072]}:m\otimes m\longrightarrow x,
 \qquad
 \text{[D073]}:x\longrightarrow m\otimes m.
```

 [D072](diagram-index.md#d072); [D073](diagram-index.md#d073)

 The black label $x$ on the internal edge is the channel.

The literal TY rule keeps every black channel once: 

```latex
s\otimes m\cong m\cong m\otimes s,
 \qquad
 m\otimes m\cong\bigoplus_{x\in S}x,
 \qquad
 \operatorname{id}_{m\otimes m}=\sum_{x\in S}\text{[D074]}.
```

 [D074](diagram-index.md#d074)

 Our main question is whether different fusion trees for these rules can be related by invertible reassociation maps.


<a id="section-3b"></a>

### 3B. The full-channel obstruction

<!-- Source: source.tex line 2047; PDF page 13. -->


<a id="sec-semigroup-obstruction"></a>


We start with our two monoids of order two.


<a id="ex-idempotent-obstruction"></a>


**Example 3B.1.** ($\Z/2\Z$ and the idempotent monoid) [Source](source.tex#L2051); [PDF p. 13](source.pdf#page=13).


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

 [D075](diagram-index.md#d075); [D076](diagram-index.md#d076); [D077](diagram-index.md#d077); [D078](diagram-index.md#d078)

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

 [D079](diagram-index.md#d079); [D080](diagram-index.md#d080); [D081](diagram-index.md#d081); [D082](diagram-index.md#d082)

 Hence no invertible change of fusion tree can exist for the idempotent monoid.

Recall that $S$ is a nonempty finite semigroup.


<a id="thm-semigroup-obstruction"></a>


**Theorem 3B.2.** (The full channel rule forces a group) [Source](source.tex#L2090); [PDF p. 14](source.pdf#page=14).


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

 [D083](diagram-index.md#d083); [D084](diagram-index.md#d084)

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


**Definition 3C.1.** [Source](source.tex#L2131); [PDF p. 14](source.pdf#page=14).


A *TY extension over $S$* consists of a semisimple $k$-linear category with pairwise nonisomorphic simple objects $S\sqcup\{m\}$ and additive tensor product such that the full subcategory on $S$ is semigroupal, 

```latex
s\otimes t=st,\qquad s\otimes m\cong m\cong m\otimes s,
 \qquad
 m\otimes m\cong\bigoplus_{x\in S} n_xx,
```

 with $n_x\in\{0,1\}$ not all zero, together with invertible reassociation maps involving $m$ satisfying the pentagon. If $S$ is a monoid, we require its identity to be the tensor unit.

<a id="ai-statement-041"></a>


**Remark 3C.2.** [Source](source.tex#L2146); [PDF p. 14](source.pdf#page=14).


[Lemma 3C.4](#lem-stationary-channels) below determines the support of $m^2$ and its possible multiplicities in the case $n_x\in\mathbb Z_{\ge0}$ instead of $n_x\in\{0,1\}$. We however decided to study the "truly semigroupal" version with $n_x\in\{0,1\}$ instead of the more general $n_x\in\mathbb Z_{\ge0}$ version.

We first determine which black labels can occur in $m^2$. We then classify the local TY data and construct their extension to $S$.

The $smm$ and $mms$ reassociation maps preserve simple multiplicities, so


<a id="eq-stationary-channels"></a>


```latex
\begin{equation}
n_t=\sum_{sx=t}n_x=\sum_{xs=t}n_x
 \qquad(s,t\in S).
\end{equation}
```

 A nonempty subset $A\subseteq S$ is a two-sided ideal if $SA\cup AS\subseteq A$. If it is itself a group, it is called a group ideal; see, e.g., [[CP61](#bib-clpr-semigroups)].


<a id="lem-stationary-channels"></a>


**Lemma 3C.4.** [Source](source.tex#L2161); [PDF p. 14](source.pdf#page=14).


The nonzero solutions of [Equation 3C.3](#eq-stationary-channels) are exactly 

```latex
n_x=d\,\delta_{x\in A},
```

 where $d\ge1$ and $A$ is a group ideal of $S$.

**Proof.**

Let $A=\{x:n_x>0\}$. Positivity in [Equation 3C.3](#eq-stationary-channels) gives $sA=A=As$. Since $S$ is finite, left and right multiplication by any $s\in S$ therefore permute $A$. The translation argument of [Theorem 3B.2](#thm-semigroup-obstruction), applied to $A$, shows that $A$ is a group. Its own left translations are transitive, so all positive multiplicities $n_x$ are equal.

Conversely, let $e$ be the identity of a group ideal $A$. Then $se=ese=es$, and for $x\in A$, 

```latex
sx=(se)x,\qquad xs=x(es).
```

 Thus every left and right translation restricts to a permutation of $A$, so constant multiplicity on $A$ satisfies [Equation 3C.3](#eq-stationary-channels).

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

 and a scalar $\tau\in k^\times$ with $|A|\tau^2=1$. These local data and their classification are derived in [Section 4](#sec-classification). The ordinary TY calculus $\operatorname{TY}(A,\chi,\tau)$ on $A$ then extends to the ambient semigroup by replacing each black input $s$ in a recoupling coefficient by $\phi(s)$, while keeping $s$ itself on the boundary.


<a id="prop-group-ideal-extension"></a>


**Proposition 3C.5.** (Extension through a group ideal) [Source](source.tex#L2210); [PDF p. 15](source.pdf#page=15).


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


**Example 3C.7.** (The idempotent monoid: keep one channel) [Source](source.tex#L2249); [PDF p. 15](source.pdf#page=15).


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

 [D085](diagram-index.md#d085); [D086](diagram-index.md#d086); [D087](diagram-index.md#d087)

 There is only one red-red channel. The multiplicity mismatch of [Example 3B.1](#ex-idempotent-obstruction) has disappeared: both bracketings have the same simple summands.

<a id="ai-statement-045"></a>


**Example 3C.8.** (Two copies of the group) [Source](source.tex#L2269); [PDF p. 15](source.pdf#page=15).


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


**Proposition 3C.9.** [Source](source.tex#L2303); [PDF p. 16](source.pdf#page=16).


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

 [D088](diagram-index.md#d088); [D089](diagram-index.md#d089); [D090](diagram-index.md#d090); [D091](diagram-index.md#d091); [D092](diagram-index.md#d092)

 Thus $p_e\Delta_e=\operatorname{id}_e$, but the $e$-edge cannot be erased: the global tensor unit is now $1$. This distinction will become important when strands are bent or closed.


<a id="section-3d"></a>

### 3D. A directed alternative

<!-- Source: source.tex line 2334; PDF page 16. -->


<a id="sec-skew-calculus"></a>


There is another way around [Theorem 3B.2](#thm-semigroup-obstruction): keep all red-red channels, but drop invertibility of reassociation. The pentagon still makes sense for directed maps 

```latex
\alpha_{X,Y,Z}:(XY)Z\longrightarrow X(YZ).
```

 Such directed associators satisfying the pentagon, without unit data, define skew semimonoidal structures; see e.g. [[LS14](#bib-last-skew-monoidal), Section 7]. We record the smallest example, but will not pursue this direction further.


<a id="prop-skew-idempotent"></a>


**Proposition 3D.1.** (The idempotent monoid with directed reassociation) [Source](source.tex#L2346); [PDF p. 16](source.pdf#page=16).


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

The structure in [Proposition 3D.1](#prop-skew-idempotent) has no left skew-monoidal unit at $1$. For any proposed unit maps $\lambda_m:1\otimes m\to m$ and $\rho_m:m\to m\otimes1$, the middle unit triangle requires 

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


<a id="section-4"></a>

## 4. Local recoupling

<!-- Source: source.tex line 2408; PDF page 17. -->


<a id="sec-classification"></a>


[Section 3C](#sec-unitization) showed that, in multiplicity one, the red-red channels form a group ideal $A\subseteq S$. It also showed that once the recoupling data on $A\sqcup\{m\}$ are known, they extend to the ambient semigroup through 

```latex
\phi:S\longrightarrow A,\qquad \phi(s)=se=es,
```

 where $e$ is the identity of $A$.

We therefore first solve the local problem on $A\sqcup\{m\}$. This is essentially the original Tambara--Yamagami calculation [[TY98](#bib-taya-fusion-rules)], now written in our diagrammatic language and over our ground field. To derive the constraints rather than assume them, we temporarily write the group as $G$, with identity $1$, and do not assume that $G$ is abelian. The pentagon will force $G$ to be abelian and determine the usual TY data $(\chi,\tau)$. We then return to the group ideal $A$ and extend these coefficients to the full semigroup through $\phi$.

For the usual TY calculus, the arbitrary-field local classification is already contained in [[Lip10](#bib-li-generalized-ty), Example 4.6 and Corollary 4.10]; the coefficients below are in $k$. We rederive it in the diagrammatic conventions needed for the semigroup extension.


<a id="section-4a"></a>

### 4A. Vertex bases and matrix conventions

<!-- Source: source.tex line 2448; PDF page 17. -->


<a id="sec-gauge"></a>


Let $G$ be a finite group with $|G|>1$. Suppose that a finite semisimple $k$-linear monoidal category $\mathcal C$ has simple labels $\mathcal L_G=G\sqcup\{m\}$ and fusion rules in [Equation 1A.1](#eq-fusion), with $G$ in place of $A$ and its identity as tensor unit.

<a id="ai-statement-048"></a>


**Remark 4A.1.** [Source](source.tex#L2455); [PDF p. 17](source.pdf#page=17).


We assume neither rigidity nor abelianity of $G$.

Choose one representative of each isomorphism class and take the unit maps to be identities. The associators are still to be determined; this categorical model is not assumed strict.

<a id="ai-statement-049"></a>


**Remark 4A.2.** [Source](source.tex#L2464); [PDF p. 17](source.pdf#page=17).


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

 [D093](diagram-index.md#d093); [D094](diagram-index.md#d094); [D095](diagram-index.md#d095); [D096](diagram-index.md#d096)

 Thus reversing the trees interchanges fusion and splitting and inverts the change-of-basis matrix.

Changing a vertex basis is drawn as 

```latex
\begin{equation*}
(p_{rs}^t)'=z_{rs}^t\text{[D097]},\qquad
 (i_{rs}^t)'=(z_{rs}^t)^{-1}\text{[D098]}.
\end{equation*}
```

 [D097](diagram-index.md#d097); [D098](diagram-index.md#d098)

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

 After transporting [Equation 4A.5](#eq-alpha-reconstruction) to the word strictification, both bracketings have the same boundary word. In these pictures the associator is recorded by a change of tree:


<a id="eq-two-tree-moves"></a>


```latex
\begin{equation}
I_e^L=\sum_f F^{rst;u}_{f,e}I_f^R,
 \qquad
 P_e^L=\sum_f\bigl((F^{rst;u})^{-1}\bigr)_{e,f}P_f^R.
\end{equation}
```


<a id="prop-gauge"></a>


**Lemma 4A.7.** (Change of vertex bases) [Source](source.tex#L2533); [PDF p. 18](source.pdf#page=18).


Choose $z_{rs}^t\in k^\times$ for every admissible vertex, with $z_{1s}^{s}=z_{s1}^{s}=1$. Under $p_{rs}^t\mapsto z_{rs}^t p_{rs}^t$ and $i_{rs}^t\mapsto(z_{rs}^t)^{-1}i_{rs}^t$, the coefficients become


<a id="eq-gauge-f"></a>


```latex
\begin{equation}
(F')^{rst;u}_{f,e}
 =\frac{z_{st}^{f}z_{rf}^{u}}{z_{rs}^{e}z_{et}^{u}}F^{rst;u}_{f,e}.
\end{equation}
```


**Proof.**

In [Equation 4A.4](#eq-f-convention), $P_f^R$ contributes $z_{st}^{f}z_{rf}^{u}$ and $I_e^L$ contributes $(z_{rs}^{e}z_{et}^{u})^{-1}$. The factors cancel in $p_{rs}^ti_{rs}^t$, so [Equation 4A.3](#eq-resolution) is preserved.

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

 Here $\omega$ is the black cocycle of [Section 2](#sec-pointed) in the chosen vertex bases. The variables $a,b,c,x,y$ lie in $G$, and we suppress the unique channel indices of scalar entries. Each coefficient other than an entry of $T$ is nonzero. The matrix $T$ is invertible, but some entries could initially be zero. It occurs because each bracketing of $mmm$ contains $|G|$ copies of $m$; every other triple is multiplicity-free. At this stage, $\chi$ is just a function.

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

 [D099](diagram-index.md#d099); [D100](diagram-index.md#d100); [D101](diagram-index.md#d101); [D102](diagram-index.md#d102)

 The pentagon with three black labels and one red label first removes the freedom in the black cocycle.


<a id="lem-absorption-cocycle"></a>


**Lemma 4B.3.** (Trivializing the black cocycle) [Source](source.tex#L2593); [PDF p. 19](source.pdf#page=19).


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

 [D103](diagram-index.md#d103)

 The product along the upper path is $\omega(a,b,c)u(a,bc)u(b,c)$, while the lower path gives $u(ab,c)u(a,b)$. Hence $\omega(a,b,c)u(a,bc)u(b,c)=u(ab,c)u(a,b)$, so $\omega=d(u^{-1})$. Rescaling the black multiplication vertices by $z(a,b)=u(a,b)$ gives $\omega'=\omega\,du=1$ and $u'(a,b)=1$.

*End of proof.*

The remaining rescalings make five of the eight types equal to $1$.


<a id="lem-cl-normal"></a>


**Lemma 4B.4.** (Normal basis) [Source](source.tex#L2623); [PDF p. 19](source.pdf#page=19).


The vertex bases can be chosen so that


<a id="eq-cl-normal"></a>


```latex
\begin{equation}
\omega=u=v=B=E=1.
\end{equation}
```


**Proof.**

All changes below rescale a projection and inversely rescale its inclusion, as in [Lemma 4A.7](#prop-gauge). First use [Lemma 4B.3](#lem-absorption-cocycle): set $z_{ab}^{ab}=u(a,b)$ and leave the other vertex scalars equal to $1$. This makes both $\omega$ and $u$ equal to $1$. No assumption on the initial black cocycle is needed.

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

 [D104](diagram-index.md#d104); [D105](diagram-index.md#d105)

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

 [D106](diagram-index.md#d106); [D107](diagram-index.md#d107); [D108](diagram-index.md#d108); [D109](diagram-index.md#d109)

 These are associator relations, with no crossings.


<a id="section-4c"></a>

### 4C. The mixed pentagons

<!-- Source: source.tex line 2667; PDF page 20. -->


The normalized coefficients leave only $\chi$, $d$ and $T$ to determine.


<a id="lem-pentagon-table"></a>


**Lemma 4C.1.** (Pentagon equations) [Source](source.tex#L2672); [PDF p. 20](source.pdf#page=20).


In the normal basis [Equation 4B.5](#eq-cl-normal), the pentagon is equivalent to the equations in [Table 1](#tab-pentagon-equations).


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

Substitute the eight types [Equation 4B.1](#eq-cl-raw) into [Equation 4B.2](#eq-component-pentagon). A quadruple with zero or four group inputs has respectively a sum or a single scalar in each output block. In the other rows, admissibility fixes the intermediate channels. All normalized coefficients are $1$. For example, on $(a,b,m,c)$ the long path has coefficients $1,\chi(a,c),\chi(b,c)$, while the short path has $\chi(ab,c),1$. On $(m,m,m,m)$, with total output $x$, the long path sums over the middle-pair channel $b$ and contributes $T_{c,b}d(b,x)T_{b,a}$. The short path is admissible precisely when $ac=x$, with both coefficients $1$. The other rows are read in the same way. Together they cover all $2^4=16$ input patterns.

Here is one of these cases spelled out; the others are similar. The $(a,b,m,c)$ pentagon has the following splitting trees: 

```latex
\begin{equation*}
\text{[D110]}
\end{equation*}
```

 [D110](diagram-index.md#d110)

 The product along the upper path is $\chi(a,c)\chi(b,c)$; along the lower path it is $\chi(ab,c)$. The $(a,m,b,c)$ row gives multiplicativity in the second variable. Thus $\chi$ is a bicharacter, normalized by $\chi(1,a)=\chi(a,1)=1$.

*End of proof.*

The one-red pentagons make $\chi$ multiplicative. The three-red pentagons then determine $T$ up to one scalar and force symmetry.


<a id="lem-cl-fourier-form"></a>


**Lemma 4C.2.** (Bicharacter and recoupling matrix) [Source](source.tex#L2734); [PDF p. 21](source.pdf#page=21).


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

The $abmc$ and $ambc$ rows of [Table 1](#tab-pentagon-equations) make $\chi$ multiplicative in both variables, and the unit vertices give $\chi(1,a)=\chi(a,1)=1$.

The $ammm$ and $mmma$ rows give 

```latex
T_{y,a}=\chi(a,y)^{-1}T_{y,1},
 \qquad
 T_{a,1}=T_{1,1}.
```

 Hence [Equation 4C.3](#eq-cl-fourier-form) holds with $\tau=T_{1,1}\neq0$.

The two remaining three-$m$ pentagons are 

```latex
\text{[D111]}
,
 \text{[D112]}.
```

 [D111](diagram-index.md#d111); [D112](diagram-index.md#d112)

 Reading the two routes gives 

```latex
d(a,x)=\frac{T_{y,x}}{T_{ay,x}}=\chi(x,a),
 \qquad
 d(a,y)=\frac{T_{y,x}}{T_{y,xa}}=\chi(a,y).
```

 Thus [Equation 4C.4](#eq-cl-symmetry) holds, and $\chi$ is symmetric.

*End of proof.*


<a id="section-4d"></a>

### 4D. Nondegeneracy and abelianity

<!-- Source: source.tex line 2776; PDF page 21. -->


Invertibility of $T$ means that distinct channels must remain distinguishable after recoupling.


<a id="prop-cl-abelian"></a>


**Proposition 4D.1.** [Source](source.tex#L2781); [PDF p. 21](source.pdf#page=21).


The bicharacter $\chi$ is nondegenerate and $G$ is abelian.

**Proof.**

If $\chi(a,b)=\chi(c,b)$ for every $b$, then [Equation 4C.3](#eq-cl-fourier-form) makes columns $a,c$ of $T$ equal. Since $T$ is invertible, $a=c$. Thus $\chi$ is nondegenerate.

For abelianity, multiplicativity gives $\chi(ab,-)=\chi(ba,-)$, hence 

```latex
\begin{equation*}
\text{[D113]}
 =\sum_{y\in G}\frac{\tau}{\chi(ab,y)}
       \text{[D114]}
 =\text{[D115]}.
\end{equation*}
```

 [D113](diagram-index.md#d113); [D114](diagram-index.md#d114); [D115](diagram-index.md#d115)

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


**Example 4D.2.** (A nonabelian fusion ring) [Source](source.tex#L2810); [PDF p. 22](source.pdf#page=22).


Take $G=S_3$. Every character $G\to\mathbb C^\times$ is trivial on $h=(123)\in[G,G]$. Hence any bicharacter would satisfy $\chi(h,b)=\chi(1,b)=1$ for all $b$. The proposed recoupling would identify 

```latex
\begin{equation*}
\text{[D116]}
 =\sum_{b\in S_3}\tau\,
      \text{[D117]}
 =\text{[D118]}.
\end{equation*}
```

 [D116](diagram-index.md#d116); [D117](diagram-index.md#d117); [D118](diagram-index.md#d118)

 Contract with $P_h^L$: the two sides give $\operatorname{id}_m$ and $0$. Thus these associative fusion rules have no fusion category realization over $\mathbb C$.


<a id="ex-cl-failures"></a>


**Example 4D.3.** (Nondegeneracy and symmetry) [Source](source.tex#L2826); [PDF p. 22](source.pdf#page=22).


Work over $\mathbb C$. For $A=G_2=\{1,g\}$, the trivial bicharacter would give $T=\tau\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$. Its two columns agree, so recoupling would send $I_1^L-I_g^L$ to zero. Nondegeneracy does not imply symmetry. On $A=(\mathbb F_2)^2$, let $\chi(x,y)=(-1)^{x^{\mathsf T}By}$ with $B=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$. This is a nondegenerate bicharacter, but $\chi(e_1,e_2)=-1$ and $\chi(e_2,e_1)=1$. The two pentagons in the proof of [Lemma 4C.2](#lem-cl-fourier-form) would require $d(e_1,e_2)$ to equal both $1$ and $-1$. An invertible Fourier matrix alone is therefore insufficient.


<a id="section-4e"></a>

### 4E. The Fourier matrix and the four-red pentagon

<!-- Source: source.tex line 2841; PDF page 22. -->


By [Lemma 4C.2](#lem-cl-fourier-form), the three-red recoupling matrix is 

```latex
F_{b,a}=\tau\chi(a,b)^{-1}.
```

 We call $F$ the Fourier matrix. (In the normal basis, $F=T$.) Only the four-red pentagon remains; character orthogonality will determine its normalization.


<a id="lem-fourier"></a>


**Lemma 4E.1.** (The Fourier matrix) [Source](source.tex#L2850); [PDF p. 22](source.pdf#page=22).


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

If $a=c$, every summand in [Equation 4E.2](#eq-orthogonality) is $1$. Otherwise choose $z$ with $\chi(ac^{-1},z)\ne1$; replacing $b$ by $zb$ multiplies the sum by this scalar, so the sum is zero. Under the assumption $N\tau^2=1$, the matrix with entries $\tau\chi(a,b)$ is therefore the inverse of $F$. Contracting a splitting tree with its fusion tree expresses the same identity: 

```latex
\begin{equation*}
\text{[D119]}
 =\tau^2\sum_b\chi(a,b)\chi(c,b)^{-1}\,\text{[D120]}
 =\delta_{a,c}\,\text{[D121]}.
\end{equation*}
```

 [D119](diagram-index.md#d119); [D120](diagram-index.md#d120); [D121](diagram-index.md#d121)

 Multiplying two copies of $F$ gives $\tau^2\sum_b\chi(ac,b)^{-1}=\delta_{c,a^{-1}}$, proving $F^2=J$ and $F^4=I$. Two opposite tree moves use $F^{-1}F$, not $F^2$.

*End of proof.*


<a id="prop-cl-tau"></a>


**Proposition 4E.3.** (The normalization) [Source](source.tex#L2881); [PDF p. 22](source.pdf#page=22).


The remaining condition on the normal associators is $N\tau^2=1$. Conversely, a symmetric nondegenerate bicharacter on a finite abelian group, together with such a $\tau$, satisfies all sixteen pentagons in [Table 1](#tab-pentagon-equations).

**Proof.**

The four-$m$ pentagon is

[D122: drawing](diagram-index.md#d122)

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

 by [Equation 4E.2](#eq-orthogonality). The other path has coefficient $1$ precisely when $ac=x$, so the two routes agree.

For the converse, multiplicativity checks the one-$m$ and two-$m$ rows of [Table 1](#tab-pentagon-equations). Substituting 

```latex
T_{y,x}=\frac{\tau}{\chi(x,y)},
 \qquad
 d(a,x)=\chi(a,x)
```

 checks the four three-$m$ rows, while the remaining normalized rows are identities. Hence all pentagons hold. In particular, $N\ne0$ in $k$; there are two choices of $\tau$ when $\operatorname{char}k\ne2$, and one in characteristic $2$.

*End of proof.*


<a id="ex-z3-recoupling"></a>


**Example 4E.5.** (Recoupling for $\Z/3\Z$) [Source](source.tex#L2926); [PDF p. 23](source.pdf#page=23).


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

 [D123](diagram-index.md#d123); [D124](diagram-index.md#d124)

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

 [D125](diagram-index.md#d125); [D126](diagram-index.md#d126); [D127](diagram-index.md#d127); [D128](diagram-index.md#d128); [D129](diagram-index.md#d129)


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

 [D130](diagram-index.md#d130); [D131](diagram-index.md#d131); [D132](diagram-index.md#d132); [D133](diagram-index.md#d133); [D134](diagram-index.md#d134)

 The short route is 

```latex
\text{[D135]}
 =\text{[D136]}
 =\text{[D137]}.
```

 [D135](diagram-index.md#d135); [D136](diagram-index.md#d136); [D137](diagram-index.md#d137)

 Thus both routes give the same tree with coefficient $1$.

<a id="ai-statement-061"></a>


**Example 4E.6.** (The cyclic group of order four) [Source](source.tex#L3006); [PDF p. 24](source.pdf#page=24).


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

The parameters are read from the $amb$ move in [Equation 4B.6](#eq-cl-mixed-pictures) and the unit-channel overlap


<a id="eq-cl-tau-overlap"></a>


```latex
\begin{equation}
P_1^R\alpha_{m,m,m}I_1^L=\text{[D138]}=\tau\text{[D139]}.
\end{equation}
```

 [D138](diagram-index.md#d138); [D139](diagram-index.md#d139)

 Here $p_1i_1=\operatorname{id}_1$; no choice of cup or cap is involved.


<a id="lem-cl-invariants"></a>


**Lemma 4E.9.** [Source](source.tex#L3038); [PDF p. 24](source.pdf#page=24).


With the unit vertices fixed, $\chi(a,b)$ and $T_{1,1}$ are invariant under arbitrary vertex rescalings.

**Proof.**

The rescaling factors in [Equation 4A.8](#eq-gauge-f) are respectively 

```latex
\begin{equation*}
\frac{z_{mb}^{m}z_{am}^{m}}{z_{am}^{m}z_{mb}^{m}}=1,
 \qquad
 \frac{z_{mm}^{1}z_{m1}^{m}}{z_{mm}^{1}z_{1m}^{m}}=1.
\end{equation*}
```

 Use $z_{m1}^{m}=z_{1m}^{m}=1$ in the second factor. The projection and inclusion in [Equation 4E.8](#eq-cl-tau-overlap) acquire reciprocal scalars, so vertex rescaling cannot remove $\tau$.

*End of proof.*


<a id="thm-cl-classification"></a>


**Theorem 4E.10.** (Classification) [Source](source.tex#L3054); [PDF p. 25](source.pdf#page=25).


Let $|G|>1$. The rules in [Equation 1A.1](#eq-fusion), with the group identity as tensor unit, admit a finite semisimple $k$-linear monoidal category precisely when $G$ is abelian and $|G|\ne0$ in $k$. Every such category is automatically rigid and is monoidally equivalent to $\operatorname{TY}(A,\chi,\tau)$ for a symmetric nondegenerate bicharacter $\chi$ and $|A|\tau^2=1$.

Two data give $k$-linearly monoidally equivalent categories if and only if there is a group isomorphism $f:A\to A'$ such that


<a id="eq-cl-isometry"></a>


```latex
\begin{equation}
\chi'\big(f(a),f(b)\big)=\chi(a,b)\quad(a,b\in A),\qquad \tau'=\tau.
\end{equation}
```


**Proof.**

[Lemma 4B.4](#lem-cl-normal) and [Lemma 4C.2](#lem-cl-fourier-form), together with [Proposition 4D.1](#prop-cl-abelian) and [Proposition 4E.3](#prop-cl-tau), prove necessity and determine all eight coefficient types in the normal basis.

Conversely, the displayed formulas define associators on the semisimple category with simple labels $A\sqcup\{m\}$. The scalar and permutation blocks are invertible. The remaining block has inverse $(T^{-1})_{x,y}=\tau\chi(x,y)$ by [Lemma 4E.1](#lem-fourier). [Proposition 4E.3](#prop-cl-tau) proves the pentagon, and the unit conventions prove the triangle.

For rigidity, take $a^*=a^{-1}$, $m^*=m$ and 

```latex
\operatorname{coev}_a=i_{a,a^{-1}}^1,\quad \operatorname{ev}_a=p_{a^{-1},a}^1,
 \qquad \operatorname{coev}_m=i_1,\quad \operatorname{ev}_m=\tau^{-1}p_1.
```

 The group-labelled snakes have coefficient $1$. The two $m$-snakes have coefficients $\tau^{-1}T_{1,1}$ and $\tau^{-1}(T^{-1})_{1,1}$, both equal to $1$. Duality extends to finite direct sums, so this is a fusion category over $k$.

To obtain such data whenever $|A|\ne0$ in $k$, write $A=\prod_j\mathbb Z/n_j\mathbb Z$ and choose a primitive $n_j$-th root $\zeta_j\in k$. Such roots exist because $k$ is algebraically closed and each $n_j$ is prime to its characteristic. Then $\chi(x,y)=\prod_j\zeta_j^{x_jy_j}$ is symmetric and nondegenerate. Algebraic closure also supplies $\tau$ with $|A|\tau^2=1$.

A monoidal equivalence must send invertible simples to invertible simples, inducing $f:A\to A'$, and must send the unique noninvertible simple $m$ to $m'$. After this relabelling, its effect on the one-dimensional vertex spaces is a collection of nonzero scalars. The unit can be normalized, so [Lemma 4E.9](#lem-cl-invariants) forces [Equation 4E.11](#eq-cl-isometry). Conversely, such an $f$ relabels every vertex and channel. All associator coefficients then agree, giving a monoidal equivalence.

*End of proof.*

For fixed $A$, we therefore take symmetric nondegenerate bicharacters up to $\operatorname{Aut}(A)$, together with one choice of $\tau$ in characteristic $2$ and two otherwise, as in [[TY98](#bib-taya-fusion-rules)] and [[Lip10](#bib-li-generalized-ty), Example 4.6].

When $A=\{1\}$, the same calculation gives $\tau^2=1$ and $\alpha_{m,m,m}=\tau\operatorname{id}_m$. Here $m^2=1$, giving one pointed category on $\mathbb Z/2\mathbb Z$ in characteristic $2$, and two otherwise. In the equivalence argument, $m$ is the unique simple distinct from the tensor unit.

<a id="ai-statement-064"></a>


**Example 4E.12.** (The two order-two data) [Source](source.tex#L3120); [PDF p. 25](source.pdf#page=25).


Work over $\mathbb C$. For $A=G_2=\{1,g\}$ with the nondegenerate bicharacter $\chi(g,g)=-1$ we have 

```latex
\begin{equation*}
T=\frac{\nu}{\sqrt2}
   \begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 \text{[D140]}=\frac{\nu}{\sqrt2}\text{[D141]},\qquad \nu=\pm1.
\end{equation*}
```

 [D140](diagram-index.md#d140); [D141](diagram-index.md#d141)

 Thus there are two monoidal classes, distinguished by the displayed overlap.


<a id="ex-cl-cyclic"></a>


**Example 4E.13.** (Relabelling a cyclic group) [Source](source.tex#L3132); [PDF p. 25](source.pdf#page=25).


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

 [D142](diagram-index.md#d142); [D143](diagram-index.md#d143)

 Both channel labels must be relabelled. For $n=3$, every unit has square $1$, so $k=1$ and $k=2$ are inequivalent. Together with $\tau=\pm1/\sqrt3$ this gives four monoidal classes. In particular, replacing $\chi$ by $\chi^{-1}$ need not preserve the category. For $n=5$, the two orbits are $\{1,4\}$ and $\{2,3\}$, again giving four classes. For example, $u=2$ identifies $k=1$ with $k'=4$ since $4\cdot2^2\equiv1\pmod5$.

Allowing a nonsemisimple tensor category does not remove the restriction on $|G|$: the same Grothendieck rules already force products of simples to split.


<a id="prop-ty-splitting"></a>


**Proposition 4E.14.** (Splitting the TY products) [Source](source.tex#L3163); [PDF p. 26](source.pdf#page=26).


Let $\mathcal T$ be a finite tensor category over $k$ with simples $G\sqcup\{m\}$, where $G$ is a finite group with $|G|>1$, and with multiplication [Equation 1A.1](#eq-fusion) in its Grothendieck ring. Then 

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

Thus all products of simples split, and their duals are simple. The full additive subcategory generated by them is therefore semisimple, tensor-closed and rigid, with the original tensor unit. Applying [Theorem 4E.10](#thm-cl-classification) shows that $G$ is abelian and $|G|\ne0$ in $k$. In particular, if $\operatorname{char}k$ divides $|G|$, then [Equation 4E.4](#eq-cl-tau-forced) would give $0=1$.

*End of proof.*

<a id="ai-statement-067"></a>


**Remark 4E.15.** [Source](source.tex#L3206); [PDF p. 26](source.pdf#page=26).


[Proposition 4E.14](#prop-ty-splitting) says that the products of simples split and their full additive subcategory is TY. It does not assert that every object of the original finite tensor category is semisimple.

For comparison, in characteristic zero the nonsemisimple near-group categories of [[Seb26](#bib-se-nonsemisimple-near-group), Sections 2 and 3.1] have a simple projective $Q$ whose square involves projective covers. Their Grothendieck rules are therefore genuinely different from the TY rules considered here.


<a id="section-5"></a>

## 5. Global recoupling

<!-- Source: source.tex line 3216; PDF page 26. -->


<a id="sec-relations"></a>


We now return to the semigroup $S$.


<a id="section-5a"></a>

### 5A. The associators on semigroup labels

<!-- Source: source.tex line 3220; PDF page 26. -->


<a id="sec-normal-associators"></a>


Recall that a TY datum on $A$ consists of a symmetric nondegenerate bicharacter $\chi$ and a scalar $\tau$ with $|A|\tau^2=1$. We write $\mathcal C_A=\operatorname{TY}(A,\chi,\tau)$ for the corresponding local TY category.

Let $A\subseteq S$ be a group ideal, with identity $e$, and recall the homomorphism $\phi:S\longrightarrow A,\phi(s)=se=es$. The local coefficients extend to $S$ by applying $\phi$ to every black label appearing in a coefficient, while leaving the boundary label itself unchanged.


<a id="def-cs"></a>


**Definition 5A.1.** [Source](source.tex#L3236); [PDF p. 26](source.pdf#page=26).


The *TY extension associated to* $(S,A,\chi,\tau)$ is the semisimple $k$-linear category $\mathcal C_S$ with simple labels $S\sqcup\{m\}$, fusion rules [Equation 3C.6](#eq-group-ideal-rules), and the following associators.

We use the black gauge $\omega=1$ and the normal vertex bases fixed above. The arrows below display categorical associators in splitting-tree bases. The fusion equalities in the presentation use their inverse coefficients. For $s,t,u\in S$ and $a,b,x\in A$, 

```latex
\begin{gather*}
\text{[D144]}
\xmapsto{\alpha_{s,t,u}}
\text{[D145]},
\qquad
\text{[D146]}
\xmapsto{\alpha_{s,t,m}}
\text{[D147]},
\\[1.5ex]
\text{[D148]}
\xmapsto{\alpha_{s,m,t}}
\chi\big(\phi(s),\phi(t)\big)
\text{[D149]},
\qquad
\text{[D150]}
\xmapsto{\alpha_{m,s,t}}
\text{[D151]},
\\[1.5ex]
\text{[D152]}
\xmapsto{\alpha_{s,m,m}}
\text{[D153]},
\qquad
\text{[D154]}
\xmapsto{\alpha_{m,s,m}}
\chi\big(\phi(s),x\big)\,
\text{[D155]},
\\[1.5ex]
\text{[D156]}
\xmapsto{\alpha_{m,m,s}}
\text{[D157]},
\qquad
\text{[D158]}
\xmapsto{\alpha_{m,m,m}}
\sum_{b\in A}\tau\chi(a,b)^{-1}
\text{[D159]}.
\end{gather*}
```

 [D144](diagram-index.md#d144); [D145](diagram-index.md#d145); [D146](diagram-index.md#d146); [D147](diagram-index.md#d147); [D148](diagram-index.md#d148); [D149](diagram-index.md#d149); [D150](diagram-index.md#d150); [D151](diagram-index.md#d151); [D152](diagram-index.md#d152); [D153](diagram-index.md#d153); [D154](diagram-index.md#d154); [D155](diagram-index.md#d155); [D156](diagram-index.md#d156); [D157](diagram-index.md#d157); [D158](diagram-index.md#d158); [D159](diagram-index.md#d159)

 Here inverses are taken in $A$. If $S$ is a monoid, then $\phi(1)=e$ and associators involving the global unit are identities.

From now on we say msemigroupal to mean semigroupal on the semigroup input together with the fusion rules for $m$ in [Proposition 3C.5](#prop-group-ideal-extension).


<a id="prop-ambient-recoupling"></a>


**Proposition 5A.2.** (Transfer of recoupling) [Source](source.tex#L3286); [PDF p. 27](source.pdf#page=27).


These formulas define the category $\mathcal C_S$ of [Proposition 3C.5](#prop-group-ideal-extension). They give a faithful functor preserving tensor products up to the natural identifications, that is, a msemigroupal functor 

```latex
F_\phi:\mathcal C_S\longrightarrow\mathcal C_A,\qquad s\longmapsto\phi(s),\quad m\longmapsto m,
```

 monoidal when $S$ is a monoid, whose restriction to $\mathcal C_A$ is the identity.

**Proof.**

The functor keeps scalar matrix entries and direct sum copy indices, so it is faithful even when distinct labels have the same image. The identities $\phi(st)=\phi(s)\phi(t)$, $sx=\phi(s)x$ and $xs=x\phi(s)$ for $x\in A$ identify the products and admissible channels. Applying $F_\phi$ turns both routes of every mixed pentagon into the corresponding TY routes. All-black components are identities. Faithfulness therefore proves equality of the two routes in $\mathcal C_S$. For a monoid, $\phi(1)=e$ also gives compatibility with the unit.

*End of proof.*

Distinct black labels can have the same image, so the functor need not be full. The inclusion $\mathcal C_A\subset\mathcal C_S$ is full and semigroupal; it preserves the global unit exactly when $S=A$.


<a id="ex-proper-group-ideal"></a>


**Example 5A.3.** (A nontrivial proper group ideal) [Source](source.tex#L3313); [PDF p. 27](source.pdf#page=27).


Work over $\mathbb C$. Let $G_2=\{1,g\}$ with $g^2=1$, and put $S=G_2\times\{0,1\}$ with $(x,i)(y,j)=(xy,\min(i,j))$ and $A=G_2\times\{0\}$. Write $1=(1,1)$, $s=(g,1)$, $e=(1,0)$ and $a=(g,0)$. Then $1$ is the global unit, $A=\{e,a\}$ is a proper group ideal with identity $e$, and $\phi(x,i)=(x,0)$. Thus $\phi(1)=\phi(e)=e$ and $\phi(s)=\phi(a)=a$.

Choose $\chi(a,a)=-1$ and $\tau=1/\sqrt2$. Then $m^2=e\oplus a$ and 

```latex
\begin{gather*}
\text{[D160]}
 \xmapsto{\alpha_{s,m,s}}
 -\,\text{[D161]},
\\
 \text{[D162]}
 \xmapsto{\alpha_{s,m,m}}
 \text{[D163]},
 \qquad
 \text{[D164]}
 \xmapsto{\alpha_{s,m,m}}
 \text{[D165]}.
\end{gather*}
```

 [D160](diagram-index.md#d160); [D161](diagram-index.md#d161); [D162](diagram-index.md#d162); [D163](diagram-index.md#d163); [D164](diagram-index.md#d164); [D165](diagram-index.md#d165)

 Thus the recoupling coefficients and internal channels only see $\phi(s)=a$, while the boundary still remembers $s$.

The ambient category $\mathcal C_S$ has four black simple objects, twice as many as the local TY category $\mathcal C_A$, but it is no longer rigid: the global unit is $1$, whereas $m^2=e\oplus a$ contains only the local unit $e$. Thus $m$ has no ambient dual.


<a id="cor-ambient-field"></a>


**Proposition 5A.4.** (Field condition for the extension) [Source](source.tex#L3345); [PDF p. 28](source.pdf#page=28).


A finite semigroup with abelian group ideal $A$ supports the above construction precisely when $|A|\ne0$ in $k$. Its parameter satisfies $|A|\tau^2=1$; no invertibility condition on $|S|$ is imposed.

**Proof.**

For $|A|>1$, apply [Theorem 4E.10](#thm-cl-classification) and [Proposition 5A.2](#prop-ambient-recoupling). For $A=\{e\}$ use $\chi=1$ and $\tau^2=1$.

*End of proof.*

The associators determine relations between trees with the same boundary word. Together with cancellation at a vertex, these relations present $\mathcal C_S$, just as multiplication trees present $\operatorname{Vec}_S$.


<a id="section-5b"></a>

### 5B. Generators and relations

<!-- Source: source.tex line 3361; PDF page 28. -->


Fix $(S,A,\phi,\chi,\tau)$ as above and put $\mathcal L=S\sqcup\{m\}$. We use the normal basis of [Section 5A](#sec-normal-associators), with $\omega=1$ on black triples. This choice of vertex bases and the strictness of the diagram category are separate conventions. The possible outputs are 

```latex
\operatorname{Out}(s,t)=\{st\},\quad \operatorname{Out}(s,m)=\operatorname{Out}(m,s)=\{m\},\quad \operatorname{Out}(m,m)=A
 \qquad(s,t\in S).
```

 For $r,s\in\mathcal L$ and $t\in\operatorname{Out}(r,s)$ introduce $p_{rs}^t:rs\to t$ and $i_{rs}^t:t\to rs$. The input $rs$ is a word, whereas a black output $st$ is its single product label. The four vertex types, with $s,t\in S$ and $a\in A$, are


<a id="eq-generators"></a>


```latex
\begin{equation}
\begin{gathered}
 \text{[D166]},\quad\text{[D167]},
 \qquad \text{[D168]},\quad\text{[D169]},\\[1ex]
 \text{[D170]},\quad\text{[D171]},
 \qquad \text{[D172]},\quad\text{[D173]}.
\end{gathered}
\end{equation}
```

 [D166](diagram-index.md#d166); [D167](diagram-index.md#d167); [D168](diagram-index.md#d168); [D169](diagram-index.md#d169); [D170](diagram-index.md#d170); [D171](diagram-index.md#d171); [D172](diagram-index.md#d172); [D173](diagram-index.md#d173)

 Write $p_{mm}^{a}=p_a$ and $i_{mm}^{a}=i_a$. For a monoid erase only its global unit $1$ and impose $p_{1r}^r=i_{1r}^r=p_{r1}^r=i_{r1}^r=\operatorname{id}_r$. If $e\ne1$, retain the local-unit vertices and edges: 

```latex
i_e=\text{[D174]}:e\longrightarrow mm,\qquad
 p_e=\text{[D175]}:mm\longrightarrow e.
```

 [D174](diagram-index.md#d174); [D175](diagram-index.md#d175)

 For $a\in A$, put $e_a=i_ap_a$.

The vertex relations [Equation 4A.3](#eq-resolution) are drawn as 

```latex
\begin{equation*}
\text{[D176]}=\delta_{t,u}\,\text{[D177]},\qquad
 \sum_{t\in\operatorname{Out}(r,s)}\text{[D178]}=\text{[D179]}\,\text{[D180]}.
\end{equation*}
```

 [D176](diagram-index.md#d176); [D177](diagram-index.md#d177); [D178](diagram-index.md#d178); [D179](diagram-index.md#d179); [D180](diagram-index.md#d180)


The empty diagram represents $\operatorname{id}_1$ in the monoid case. Progressive isotopy preserves the ordered input and output sides, e.g.:


```latex
\begin{equation*}
\text{[D181]}=\text{[D182]},\qquad
 \text{[D183]}=\text{[D184]}.
\end{equation*}
```

 [D181](diagram-index.md#d181); [D182](diagram-index.md#d182); [D183](diagram-index.md#d183); [D184](diagram-index.md#d184)

 The interchange law of [Remark 2C.5](#remark-isotopy) applies to these vertices and to whole subdiagrams. No bends are included among these generators.

Moreover, the associators in [Section 5A](#sec-normal-associators) act on splitting trees. The fusion form [Equation 4A.6](#eq-two-tree-moves) uses $F^{-1}$ and gives the defining tree relations. For $s,t,u\in S$ and $a,b,x\in A$, the relations are:


<a id="eq-r-aaa"></a>


```latex
\begin{gather}
\begin{gathered}
\text{[D185]}
 =\text{[D186]},
 \text{[D187]}
 =\text{[D188]},
\\[1ex]
 \text{[D189]}
 =\chi\big(\phi(s),\phi(t)\big)^{-1}\text{[D190]},
 \text{[D191]}
 =\text{[D192]}.
\end{gathered}
\end{gather}
```

 [D185](diagram-index.md#d185); [D186](diagram-index.md#d186); [D187](diagram-index.md#d187); [D188](diagram-index.md#d188); [D189](diagram-index.md#d189); [D190](diagram-index.md#d190); [D191](diagram-index.md#d191); [D192](diagram-index.md#d192)

 With two red inputs, the outer black label changes the group channel, while a middle black label contributes a scalar:


<a id="eq-r-amm"></a>
<a id="eq-r-mam"></a>


```latex
\begin{gather}
\text{[D193]}
 =\text{[D194]},\\[1ex]
 \text{[D195]}
 =\chi\big(\phi(s),x\big)^{-1}\text{[D196]},
 \text{[D197]}
 =\text{[D198]}.
\end{gather}
```

 [D193](diagram-index.md#d193); [D194](diagram-index.md#d194); [D195](diagram-index.md#d195); [D196](diagram-index.md#d196); [D197](diagram-index.md#d197); [D198](diagram-index.md#d198)

 With three red inputs, the fusion coefficients are the entries of $F^{-1}$:


<a id="eq-r-mmm"></a>


```latex
\begin{equation}
\text{[D199]}
 =\sum_{b\in A}\tau\chi(a,b)\text{[D200]}.
\end{equation}
```

 [D199](diagram-index.md#d199); [D200](diagram-index.md#d200)


<a id="def-d"></a>
<a id="def-vertex"></a>


**Definition 5B.6.** [Source](source.tex#L3443); [PDF p. 29](source.pdf#page=29).


The diagram category $\mathcal D(S;A,\chi,\tau)$ is the $k$-linear strict msemigroupal category generated by [Equation 5B.1](#eq-generators), modulo [Equation 4A.3](#eq-resolution) and [Equation 5B.2](#eq-r-aaa)--[Equation 5B.5](#eq-r-mmm). For nonunital $S$ its objects are nonempty words in $\mathcal L$. For a monoid it is strict monoidal, with objects the words in $(S\setminus\{1\})\sqcup\{m\}$ including the empty word, and the global-unit convention above. Diagrams are taken up to progressive planar isotopy, preserving every vertex's ordered input and output sides. As before, $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ adjoins finite direct sums and matrices of morphisms.

For $S=A$ the category $\mathcal D(S;A,\chi,\tau)$ is the TY diagram category $\mathcal D(A,\chi,\tau)$.


<a id="lem-splitting-relations"></a>


**Lemma 5B.7.** (Splitting relations) [Source](source.tex#L3458); [PDF p. 29](source.pdf#page=29).


The relations of $\mathcal D(S;A,\chi,\tau)$ imply the splitting equations [Equation 4A.6](#eq-two-tree-moves), obtained by strictifying the associator formulas.

**Proof.**

Multiply the fusion relation by the matrix $F$ to obtain $P_f^R=\sum_e F_{f,e}P_e^L$. Contract with $I_g^L$ and use [Equation 4A.3](#eq-resolution) at its two vertices: 

```latex
P_f^RI_g^L=\sum_eF_{f,e}P_e^LI_g^L=F_{f,g}\operatorname{id}_u.
```

 Applying the resolution twice also gives $\operatorname{id}_{rst}=\sum_{u,f}I_f^RP_f^R$. Hence $I_g^L=\sum_fF_{f,g}I_f^R$, as required.

*End of proof.*


<a id="lem-evaluation"></a>


**Lemma 5B.8.** (Evaluation) [Source](source.tex#L3475); [PDF p. 29](source.pdf#page=29).


Sending a word to its left-associated tensor product in $\mathcal C_S$ and vertices to the normal projections and inclusions defines a functor $\mathcal E:\mathcal D(S;A,\chi,\tau)\to\mathcal C_S$. Its tensor maps are the natural reassociations, so it is strong semigroupal, and monoidal when $S$ is a monoid.

**Proof.**

The projections and inclusions in $\mathcal C_S$ satisfy [Equation 4A.3](#eq-resolution). By $F=P_R\alpha I_L$, comparing fusion trees uses $F^{-1}$ and gives exactly [Equation 5B.2](#eq-r-aaa)--[Equation 5B.5](#eq-r-mmm). The pentagon proved in [Proposition 5A.2](#prop-ambient-recoupling) makes these comparisons compatible with tensor product.

Equivalently, first evaluate in the word strictification of $\mathcal C_S$, where the diagram relations hold as equalities. The functor back to $\mathcal C_S$ sends each word to its left-associated product and has the stated reassociations as tensor maps. For a monoid these also respect the unit maps.

*End of proof.*


<a id="ex-order-two-red-relations"></a>


**Example 5B.9.** (The two order-two monoids) [Source](source.tex#L3497); [PDF p. 30](source.pdf#page=30).


For $A=G_2=\{1,g\}$ with $g^2=1$, nondegeneracy gives $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$, $\nu=\pm1$ over $\mathbb C$. The two red channels resolve the identity, 

```latex
\text{[D201]}\,\text{[D202]}
 =\text{[D203]}+\text{[D204]},
```

 [D201](diagram-index.md#d201); [D202](diagram-index.md#d202); [D203](diagram-index.md#d203); [D204](diagram-index.md#d204)

 and the three-red splitting relations are


<a id="eq-z2-f-rows"></a>


```latex
\begin{equation}
\text{[D205]}
 \!{=}\frac{\nu}{\sqrt2}\left(
     \text{[D206]}
    \!\!\!{+}\!\!\!\text{[D207]}\right),\!
 \text{[D208]}
 \!{=}\frac{\nu}{\sqrt2}\left(
     \text{[D209]}
    \!\!\!{-}\!\!\!\text{[D210]}\right).
\end{equation}
```

 [D205](diagram-index.md#d205); [D206](diagram-index.md#d206); [D207](diagram-index.md#d207); [D208](diagram-index.md#d208); [D209](diagram-index.md#d209); [D210](diagram-index.md#d210)

 Here $F=F^{-1}$, so the fusion relations have the same coefficients as [Equation 5B.10](#eq-z2-f-rows). For example, 

```latex
\begin{equation*}
\text{[D211]}
 =\frac{\nu}{\sqrt2}\left(
 \text{[D212]}-\text{[D213]}\right).
\end{equation*}
```

 [D211](diagram-index.md#d211); [D212](diagram-index.md#d212); [D213](diagram-index.md#d213)

 The mixed relations remember the bicharacter sign: 

```latex
\begin{equation*}
\begin{gathered}
 \text{[D214]}=-\text{[D215]},
 \text{[D216]}=\text{[D217]},
 \text{[D218]}=-\text{[D219]}.
\end{gathered}
\end{equation*}
```

 [D214](diagram-index.md#d214); [D215](diagram-index.md#d215); [D216](diagram-index.md#d216); [D217](diagram-index.md#d217); [D218](diagram-index.md#d218); [D219](diagram-index.md#d219)


For the idempotent monoid $E_2=\{1,e\}$, $e^2=e$, the group ideal is $A=\{e\}$. The restricted rule has only one red channel: 

```latex
\text{[D220]}\,\text{[D221]}=\text{[D222]}.
```

 [D220](diagram-index.md#d220); [D221](diagram-index.md#d221); [D222](diagram-index.md#d222)

 Writing $\tau^2=1$ for its three-red coefficient, the only nontrivial recoupling is 

```latex
\begin{equation*}
\text{[D223]}
 =\tau\,\text{[D224]}.
\end{equation*}
```

 [D223](diagram-index.md#d223); [D224](diagram-index.md#d224)

 Notice that here the three simple objects themselves form the monoid 

```latex
M_3=\{1,e,m\},\qquad e^2=e,\quad em=me=m,\quad m^2=e.
```

 Thus this example is exactly a monoid-graded category $\operatorname{Vec}_{{M_3}}^\omega$ of [Section 2](#sec-pointed), and its monoidal structures are classified by $H^3(M_3,k^\times)$.


<a id="section-5c"></a>

### 5C. Fusion trees

<!-- Source: source.tex line 3552; PDF page 30. -->


<a id="sec-basis"></a>


A tree successively resolves a word into simple summands. Unlike the all-black case, its internal channels need not be unique.

<a id="ai-statement-076"></a>


**Definition 5C.1.** (Fusion trees) [Source](source.tex#L3557); [PDF p. 30](source.pdf#page=30).


Fix a planar binary tree $T$ with ordered leaves $w=s_1\cdots s_n$. A labelling is *admissible* if the output at every vertex belongs to $\operatorname{Out}(r,s)$ for its two inputs. Denote by $\Lambda_T(w;t)$ the labellings with root $t$. Composing projections gives $P^T_\lambda:w\to t$; composing inclusions in the reverse order gives $I^T_\lambda:t\to w$. A one-leaf tree is a strand; a monoid also has the empty tree, with root $1$ and map $\operatorname{id}_1$.


<a id="lem-trees"></a>


**Lemma 5C.2.** [Source](source.tex#L3567); [PDF p. 30](source.pdf#page=30).


For each fixed tree $T$, 

```latex
\begin{equation*}
P^T_\lambda I^T_\mu=\delta_{\lambda,\mu}\operatorname{id}_t,
 \qquad
 \sum_{t\in\mathcal L}\sum_{\lambda\in\Lambda_T(w;t)}
 I^T_\lambda P^T_\lambda=\operatorname{id}_w.
\end{equation*}
```

 The first expression is zero when the two root labels differ.

**Proof.**

Stack the splitting tree below the fusion tree. Cancel matching branches from the leaves towards the root using 

```latex
\text{[D225]}=\delta_{t,u}\text{[D226]}.
```

 [D225](diagram-index.md#d225); [D226](diagram-index.md#d226)

 If a label fails to match, the diagram is zero; otherwise only the root strand remains. For the second identity, we reverse the induction using 

```latex
\text{[D227]}\,\text{[D228]}=\sum_{t\in\operatorname{Out}(r,s)}\text{[D229]}.
```

 [D227](diagram-index.md#d227); [D228](diagram-index.md#d228); [D229](diagram-index.md#d229)

 Sum at the root and then in each subtree. Strands and empty trees need no replacement.

*End of proof.*


<a id="lem-rotation"></a>


**Lemma 5C.3.** (Change of tree) [Source](source.tex#L3591); [PDF p. 31](source.pdf#page=31).


Let $T,T'$ have the same ordered leaves and root. The families $\{P^T_\lambda\}$ and $\{P^{T'}_\mu\}$ are related by an invertible matrix. The same holds for the splitting families.

**Proof.**

A rotation $((T_1T_2)T_3)\leftrightarrow(T_1(T_2T_3))$ is one of [Equation 5B.2](#eq-r-aaa)--[Equation 5B.5](#eq-r-mmm) applied at the three subtree roots. The first seven matrices are invertible monomial matrices; the last is invertible by [Lemma 4E.1](#lem-fourier). Any tree can be changed to the left comb: rotate at the root until the right subtree is a leaf, then repeat on the left subtree. For splitting maps use [Lemma 5B.7](#lem-splitting-relations).

*End of proof.*

Choose a left comb for each word and omit its superscript. For $\lambda\in\Lambda(u;t)$ and $\mu\in\Lambda(v;t)$ put


<a id="eq-normal-form"></a>


```latex
\begin{equation}
E^t_{\mu,\lambda}=I_\mu P_\lambda:u\longrightarrow v.
\end{equation}
```

 We abbreviate the chosen trees by fans, with ordered boundaries $u,v$: 

```latex
\begin{equation*}
E^t_{\mu,\lambda}=\text{[D230]}.
\end{equation*}
```

 [D230](diagram-index.md#d230)

 The lower tree projects $u$ onto its copy $\lambda$ of the simple $t$. The upper includes $t$ into the copy $\mu$ in $v$.


<a id="section-5d"></a>

### 5D. The presentation theorem

<!-- Source: source.tex line 3618; PDF page 31. -->


Cancellation gives the product of two tree pairs. Reassociation makes their span closed under tensor products.


<a id="prop-span"></a>


**Proposition 5D.1.** [Source](source.tex#L3623); [PDF p. 31](source.pdf#page=31).


For all words $u,v$, the maps in [Equation 5C.4](#eq-normal-form) span $\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)$.

**Proof.**

Let $M(u,v)$ be the stated span. [Lemma 5C.2](#lem-trees) puts the identities in $M$. The generating projections and inclusions also belong to $M$: use a one-vertex tree on one side and a strand on the other (the empty tree for a global-unit output).

Orthogonality gives closure under composition:


<a id="eq-matrix-product"></a>


```latex
\begin{equation}
(I_\eta P_\mu)(I_{\mu'}P_\lambda)
 =\delta_{\mu,\mu'}I_\eta P_\lambda.
\end{equation}
```


On three red strands, 

```latex
\begin{equation*}
\text{[D231]}\circ\text{[D232]}
 =\delta_{b,c}\text{[D233]}.
\end{equation*}
```

 [D231](diagram-index.md#d231); [D232](diagram-index.md#d232); [D233](diagram-index.md#d233)

 The middle trees cancel from their leaves; the remaining lower and upper channels are $d$ and $a$.

For tensor products, resolve the intermediate pair $r,s$: 

```latex
\begin{align*}
&(I_\mu P_\lambda)\otimes(I_{\mu'}P_{\lambda'})\\
 &\quad=\sum_{t\in\operatorname{Out}(r,s)}
 \underbrace{(I_\mu\otimes I_{\mu'})i_{rs}^{t}}_{\text{grafted splitting tree}}\hspace{0.5cm}
 \underbrace{p_{rs}^{t}(P_\lambda\otimes P_{\lambda'})}_{\text{grafted fusion tree}}.
\end{align*}
```

 Change both grafted trees to the chosen combs by [Lemma 5C.3](#lem-rotation). Each summand lies in $M$, also for a global-unit root.

*End of proof.*


<a id="thm-presentation"></a>


**Theorem 5D.3.** (Tree basis and equivalence) [Source](source.tex#L3658); [PDF p. 32](source.pdf#page=32).


For all words $u,v$, the tree pairs $E^t_{\mu,\lambda}$ form a basis of $\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)$. Evaluation is fully faithful and strong semigroupal, and induces $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))\simeq\mathcal C_S$, a monoidal equivalence when $S$ is a monoid. Moreover,


<a id="eq-hom-dimension"></a>


```latex
\begin{equation}
\dim\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)
 =\sum_{t\in\mathcal L}|\Lambda(u;t)|\,|\Lambda(v;t)|.
\end{equation}
```


**Proof.**

Put $\mathcal C=\mathcal C_S$. Evaluation is well-defined by [Lemma 5B.8](#lem-evaluation). For a fixed tree, 

```latex
\mathcal E(w)\cong
 \bigoplus_{t\in\mathcal L}\ \bigoplus_{\lambda\in\Lambda(w;t)}t.
```

 The image of $I_\mu P_\lambda$ is the matrix unit from copy $\lambda$ to copy $\mu$ of $t$. These images form a basis of the target Hom-space. [Proposition 5D.1](#prop-span) now proves that the functor is fully faithful and gives [Equation 5D.4](#eq-hom-dimension).

Every simple of $\mathcal C$ is the image of its strand, or of the empty word for a global unit. The additive extension is therefore essentially surjective.

*End of proof.*

<a id="ai-statement-081"></a>


**Remark 5D.5.** [Source](source.tex#L3684); [PDF p. 32](source.pdf#page=32).


By [Theorem 5D.3](#thm-presentation), every idempotent in $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ already splits, so no further completion by idempotents is needed. The diagram category remains strict; the nontrivial associators in $\mathcal C_S$ are recorded by the tensor maps of evaluation.


<a id="cor-pointed-embedding"></a>


**Proposition 5D.6.** (The black and local subcalculi) [Source](source.tex#L3691); [PDF p. 32](source.pdf#page=32).


The assignments $\mu_{s,t}\mapsto p_{st}^{st}$ and $\Delta_{s,t}\mapsto i_{st}^{st}$ give a fully faithful semigroupal functor $\mathcal P(S)\to\mathcal D(S;A,\chi,\tau)$, monoidal when $S$ is a monoid. Its additive image is $\operatorname{Vec}_S$. The local category $\operatorname{Add}(\mathcal D(A,\chi,\tau))$ embeds fully faithfully and semigroupally in $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ with image $\mathcal C_A$. Its empty word maps to $e$, so the inclusion preserves the ambient unit exactly when $S=A$.

**Proof.**

For a black word there is a unique admissible comb, with root the product of its leaves. Thus [Theorem 5D.3](#thm-presentation) gives exactly the Hom-spaces in [Lemma 2D.3](#lem-pointed-normal), with the same nonzero basis maps. The tensor relations restrict to [Equation 2C.2](#eq-pointed-inverse) and [Equation 2C.3](#eq-pointed-assoc) with $\omega=1$, so this is $\mathcal P(S)=\mathcal P(S,1)$. Apply [Theorem 2D.5](#thm-pointed-equivalence). For the local inclusion, all roots and channels remain in $A\sqcup\{m\}$, so the same basis proves fullness and faithfulness. At the local empty word, its tensor maps are the identifications $eX\cong X\cong Xe$ in $\mathcal C_A$.

*End of proof.*


<a id="cor-simples"></a>


**Proposition 5D.7.** [Source](source.tex#L3714); [PDF p. 32](source.pdf#page=32).


The simples of $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ are $S\sqcup\{m\}$. The unique positive real multiplicative dimension function on these rules is $d_{\mathrm{pos}}(s)=1$ and $d_{\mathrm{pos}}(m)=\sqrt N$. On the local fusion category these are the Frobenius--Perron dimensions $\operatorname{FPdim}(a)=1$ and $\operatorname{FPdim}(m)=\sqrt N$, distinct from categorical dimensions in $k$.

**Proof.**

The basis theorem gives one-dimensional endomorphism spaces for these labels and zero Hom-spaces between distinct labels. Every word splits into them by [Lemma 5C.2](#lem-trees). Positivity and $sm=m$ force $d_{\mathrm{pos}}(s)=1$; then $m^2=\bigoplus_a a$ forces $d_{\mathrm{pos}}(m)^2=N$. Conversely these values respect all rules, and restrict to the positive dimension function of the local fusion ring.

*End of proof.*


<a id="section-5e"></a>

### 5E. Tensor products and mixed words

<!-- Source: source.tex line 3733; PDF page 32. -->


Counting the free channels in a comb gives the tensor powers of $m$.


<a id="prop-powers"></a>


**Proposition 5E.1.** [Source](source.tex#L3737); [PDF p. 32](source.pdf#page=32).


For $r\ge1$ and $s\ge0$, 

```latex
\begin{equation*}
m^{2r}\cong\bigoplus_{a\in A}a^{\oplus N^{r-1}},\qquad
 m^{2s+1}\cong m^{\oplus N^s}.
\end{equation*}
```

 The decompositions are realized by the tree projections and inclusions. Consequently


<a id="eq-end-powers"></a>


```latex
\begin{equation}
\operatorname{End}(m^{2r})\cong\bigoplus_{a\in A}\operatorname{Mat}_{N^{r-1}}(k),\qquad
 \operatorname{End}(m^{2s+1})\cong\operatorname{Mat}_{N^s}(k).
\end{equation}
```

 In particular $\dim\operatorname{End}(m^n)=N^{n-1}$ for $n\ge1$, whereas $\operatorname{End}(m^0)=\operatorname{End}(1)=k$ only when $S$ has a global unit.

**Proof.**

The even formula starts with the channel decomposition at $r=1$. Tensor with $m$ and use $am=m$ to obtain $N^r$ copies of $m$; tensor once more to obtain $N^r$ copies of each $a$. The case $s=0$ is $m$ itself. [Lemma 5C.2](#lem-trees) supplies the decomposition maps, giving [Equation 5E.2](#eq-end-powers). Equivalently, count the $r-1$ free comb labels at an even root and the $s$ free labels at the odd root $m$.

*End of proof.*

If a word contains a red strand, all black labels can be absorbed into red strands. The number of red strands then determines its decomposition.


<a id="prop-mixed-words"></a>


**Proposition 5E.3.** (Mixed words) [Source](source.tex#L3766); [PDF p. 33](source.pdf#page=33).


Let $h(w)$ count the red strands of $w$. If $h(w)>0$, multiplication and absorption give an isomorphism $\kappa_w:w\to m^{h(w)}$. For $p=h(u)$ and $q=h(v)$, 

```latex
\begin{equation*}
\dim\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)=
 \begin{cases}
 \delta_{\pi(u),\pi(v)},&p=q=0,\\
 N^{(p+q)/2-1},&p,q>0,\quad p\equiv q\pmod2,\\
 {\bf1}_A(\pi(u))N^{r-1},&p=0,\quad q=2r>0,\\
 {\bf1}_A(\pi(v))N^{r-1},&q=0,\quad p=2r>0,\\
 0,&\text{otherwise}.
 \end{cases}
\end{equation*}
```

 Here $\pi$ is the product of a pure black word and $\mathbf1_A$ its membership indicator. Empty products occur only for monoids and have value the global $1$.

**Proof.**

Fuse each maximal block of black labels, then absorb it into the next $m$, working from left to right. Absorb a terminal block into the last $m$. All these maps are invertible by [Equation 4A.3](#eq-resolution); their composite defines $\kappa_w$.

For two pure black words use [Proposition 5D.6](#cor-pointed-embedding); otherwise use [Proposition 5E.1](#prop-powers). Two positive even powers have $N$ common roots, two odd powers have the single root $m$, and opposite parities have none. If one boundary is pure black and the other contains $2r>0$ red strands, their only possible common root is the black product. It contributes $N^{r-1}$ precisely when it lies in $A$. Summing products of multiplicities proves the formula. The tree matrix units, conjugated by the absorption maps, give bases for these Hom-spaces.

*End of proof.*


<a id="ex-ambient-mixed"></a>


**Example 5E.4.** (The idempotent boundary) [Source](source.tex#L3800); [PDF p. 33](source.pdf#page=33).


For $E_2=\{1,e\}$ with $e^2=e$ and $A=\{e\}$, the restricted rule is $mm=e$. Thus 

```latex
\operatorname{Hom}(1,mm)=0,\qquad \operatorname{Hom}(e,mm)=k\,\text{[D234]}.
```

 [D234](diagram-index.md#d234)

 For $S=A=G_2=\{1,g\}$ with $g^2=1$, both black labels occur in $mm$. More generally, a proper group ideal in a monoid gives $\operatorname{Hom}(1,m^{2r})=\operatorname{Hom}(m^{2r},1)=0$ for $r>0$.


<a id="section-6"></a>

## 6. Endomorphism algebras

<!-- Source: source.tex line 3811; PDF page 33. -->


<a id="sec-channels"></a>


We now describe the endomorphism algebras more explicitly. In the ordinary TY case these are closely related to clock--shift, generalized Clifford and twisted tensor-product algebras [[EG23](#bib-evga-ty-potts), [GKRZ20](#bib-gukirozh-twisted)]. We derive the operators directly from the TY channel projectors in the black/red calculus, uniformly for our semigroup extensions. For related diagrammatic Fourier and para constructions, see [[HPT23](#bib-hepete-planar), [JL17](#bib-jali-planar-para)].


<a id="section-6a"></a>

### 6A. Channel idempotents and matrix units

<!-- Source: source.tex line 3822; PDF page 33. -->


We focus on powers of $m$. The group identity is $e$ and $N=|A|$ is invertible in $k$. Numerical examples are over $\mathbb C$. When $S=A$, we may write $e$ as $1$.


<a id="thm-ambient-red"></a>


**Lemma 6A.1.** (Reduction to the group ideal) [Source](source.tex#L3832); [PDF p. 33](source.pdf#page=33).


For $n\ge1$, the full inclusion $\mathcal C_A\subset\mathcal C_S$ gives 

```latex
B_n:=\operatorname{End}_{\mathcal C_S}(m^n)=\operatorname{End}_{\mathcal C_A}(m^n).
```

 This identification preserves the tree matrix units and all local operators.

**Proof.**

Every positive power of $m$ lies in $\mathcal C_A$. Its channels, associators and tree products are therefore the same in both categories. The presentation below also gives independence of $\tau$.

*End of proof.*

<a id="ai-statement-088"></a>


**Remark 6A.2.** [Source](source.tex#L3847); [PDF p. 33](source.pdf#page=33).


The notation $B_n$ refers to powers of $m$; $B_n(S)$ in [Equation 2E.4](#eq-semigroup-end) refers to the sum of the black simples.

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

 [D235](diagram-index.md#d235); [D236](diagram-index.md#d236); [D237](diagram-index.md#d237); [D238](diagram-index.md#d238); [D239](diagram-index.md#d239)


<a id="ai-statement-089"></a>


**Lemma 6A.3.** [Source](source.tex#L3861); [PDF p. 34](source.pdf#page=34).


The $e_a$ form a basis of $\operatorname{End}(mm)$ and $\operatorname{End}(mm)\cong k^N$.

**Proof.**

Immediate.

*End of proof.*

On $m^3$ put $L_a=e_a\otimes\operatorname{id}_m$ and $R_b=\operatorname{id}_m\otimes e_b$, and set $M_{a,c}=I_a^LP_c^L$. Their expanded diagrams are 

```latex
M_{a,c}=\text{[D240]}.
```

 [D240](diagram-index.md#d240)

 The lower tree selects channel $c$ and fuses to $m$; the upper tree splits through channel $a$.


<a id="prop-adjacent"></a>


**Proposition 6A.4.** [Source](source.tex#L3879); [PDF p. 34](source.pdf#page=34).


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

 [D241](diagram-index.md#d241); [D242](diagram-index.md#d242)

 For example, $(L_aR_b)^2=N^{-1}L_aR_b$. Hence $NL_aR_b$ is an idempotent.

Resolve the middle projector into its right splitting and fusion trees. The two remaining overlaps are


<a id="eq-adjacent-overlaps"></a>


```latex
\begin{equation}
\text{[D243]}=\tau\chi(a,b)\text{[D244]},\qquad
 \text{[D245]}=\tau\chi(c,b)^{-1}\text{[D246]}.
\end{equation}
```

 [D243](diagram-index.md#d243); [D244](diagram-index.md#d244); [D245](diagram-index.md#d245); [D246](diagram-index.md#d246)

 The $F^{-1}$ and $F$ entries multiply to $N^{-1}\chi(ac^{-1},b)$, leaving $M_{a,c}$. Take $c=a$ for the projector sandwich and $b=e$ for all matrix units.

*End of proof.*

<a id="ai-statement-091"></a>


**Example 6A.8.** (Three strands for the group of order two) [Source](source.tex#L3912); [PDF p. 34](source.pdf#page=34).


Take $A=G_2=\{1,g\}$, $g^2=1$, $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$.

Write $L_x=e_x\otimes\operatorname{id}_m$, $R_x=\operatorname{id}_m\otimes e_x$ and $M_{x,y}=I_x^LP_y^L$ for $x,y\in\{1,g\}$: 

```latex
M_{1,1}=\text{[D247]},\quad
 M_{g,1}=\text{[D248]},\quad
 M_{1,g}=\text{[D249]},\quad
 M_{g,g}=\text{[D250]}.
```

 [D247](diagram-index.md#d247); [D248](diagram-index.md#d248); [D249](diagram-index.md#d249); [D250](diagram-index.md#d250)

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

 [D251](diagram-index.md#d251); [D252](diagram-index.md#d252); [D253](diagram-index.md#d253); [D254](diagram-index.md#d254)

 Indeed, the coefficient is $\tau\chi(x,y)\tau\chi(z,y)=\frac12\chi(xz,y)$.

An off-diagonal tree pair can be nonzero and still have square zero. For $V=2L_gR_1L_1=M_{g,1}$, 

```latex
\begin{equation*}
\text{[D255]}\circ\text{[D256]}=0,\qquad
 \text{[D257]}\circ\text{[D258]}=\text{[D259]}.
\end{equation*}
```

 [D255](diagram-index.md#d255); [D256](diagram-index.md#d256); [D257](diagram-index.md#d257); [D258](diagram-index.md#d258); [D259](diagram-index.md#d259)

 Indeed, the middle contraction in the first product is $P_1^LI_g^L=0$; in the second it is $P_g^LI_g^L=\operatorname{id}_m$. More generally, $M_{x,y}M_{z,w}=\delta_{y,z}M_{x,w}$.

<a id="ai-statement-092"></a>


**Example 6A.9.** (Adjacent channels for $\Z/3\Z$) [Source](source.tex#L3958); [PDF p. 35](source.pdf#page=35).


For the datum in [Example 4E.5](#ex-z3-recoupling), put $e=1$. Then 

```latex
\begin{equation*}
\text{[D260]}=\frac\zeta3\text{[D261]},\qquad
 \text{[D262]}=\frac13\text{[D263]},
\end{equation*}
```

 [D260](diagram-index.md#d260); [D261](diagram-index.md#d261); [D262](diagram-index.md#d262); [D263](diagram-index.md#d263)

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

 [D264](diagram-index.md#d264)


Write $e_b^{(i)}$ for the $b$-channel projector on strands $i,i+1$, and define the Fourier operator $u_i(x)$ on the same two strands by


<a id="eq-fourier-channels"></a>


```latex
\begin{equation}
\text{[D265]}=e_b,\qquad
 \text{[D266]}
 =\sum_{b\in A}\chi(x,b)\text{[D267]}.
\end{equation}
```

 [D265](diagram-index.md#d265); [D266](diagram-index.md#d266); [D267](diagram-index.md#d267)

 Placing these diagrams on strands $i,i+1$ gives $e_b^{(i)}$ and $u_i(x)$.


<a id="lem-fourier-inversion"></a>


**Lemma 6B.2.** (Fourier inversion) [Source](source.tex#L3990); [PDF p. 35](source.pdf#page=35).


For $1\le i<n$, 

```latex
e_b^{(i)}
 =\frac1N\sum_{x\in A}\chi(x,b)^{-1}u_i(x).
```


**Proof.**

This is character orthogonality, [Equation 4E.2](#eq-orthogonality).

*End of proof.*


<a id="lem-path-action"></a>


**Lemma 6B.3.** (Local action on paths) [Source](source.tex#L4002); [PDF p. 36](source.pdf#page=36).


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

For an odd position, contract the prefix to $h=a_{j-1}$. Reassociate the local tree by the splitting form of [Equation 5B.3](#eq-r-amm): 

```latex
\text{[D268]}
 =\text{[D269]}.
```

 [D268](diagram-index.md#d268); [D269](diagram-index.md#d269)

 The pair channel is $h^{-1}a_j$, with coefficient $1$. A $b$-projector therefore gives $\delta_{b,h^{-1}a_j}$, and its Fourier sum acts diagonally: 

```latex
\begin{equation*}
\text{[D270]}
 =\chi(x,h^{-1}a)\text{[D271]}.
\end{equation*}
```

 [D270](diagram-index.md#d270); [D271](diagram-index.md#d271)

 For an even position, contract the prefix to $m$. Resolve the right pair, then recouple back:


<a id="eq-graphical-local-projector"></a>


```latex
\begin{equation}
\text{[D272]}
 =\frac1N\sum_c\chi(ca^{-1},b)\text{[D273]}.
\end{equation}
```

 [D272](diagram-index.md#d272); [D273](diagram-index.md#d273)

 The coefficient is the product $(F^{-1})_{c,b}F_{b,a}$ from [Equation 6A.7](#eq-adjacent-overlaps). Fourier summation forces $xca^{-1}=e$: 

```latex
\begin{equation*}
\text{[D274]}
 =\text{[D275]}.
\end{equation*}
```

 [D274](diagram-index.md#d274); [D275](diagram-index.md#d275)

 Reattach the prefix and suffix. For the first pair, $a_0=e$ uses the local comparison $em\cong m$.

*End of proof.*


<a id="ex-local-z3"></a>
<a id="ex-z3-weyl"></a>


**Example 6B.7.** (Fourier operators for $\Z/3\Z$) [Source](source.tex#L4052); [PDF p. 36](source.pdf#page=36).


Work over $\mathbb C$. Let $A=\langle g\mid g^3=e\rangle$ and $\chi(g,g)=\zeta=e^{2\pi i/3}$. On three strands, 

```latex
\text{[D276]}
 =\zeta\text{[D277]},\qquad
 \text{[D278]}
 =\text{[D279]}.
```

 [D276](diagram-index.md#d276); [D277](diagram-index.md#d277); [D278](diagram-index.md#d278); [D279](diagram-index.md#d279)

 Thus the first Fourier operator is diagonal, while the second shifts the channel. (For Fourier transforms, matrix units and Pauli operators, compare [[JL17](#bib-jali-planar-para), Sections 6.3--6.5 and 9].) For example, 

```latex
\text{[D280]}
 =\tau^2\text{[D281]}
 =\frac13\text{[D282]},
 \qquad
 \text{[D283]}\circ\text{[D284]}
 =\text{[D285]}
 =\text{[D286]}.
```

 [D280](diagram-index.md#d280); [D281](diagram-index.md#d281); [D282](diagram-index.md#d282); [D283](diagram-index.md#d283); [D284](diagram-index.md#d284); [D285](diagram-index.md#d285); [D286](diagram-index.md#d286)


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

 [D287](diagram-index.md#d287); [D288](diagram-index.md#d288); [D289](diagram-index.md#d289)

 The coupons expand into the channel projectors of [Equation 6B.1](#eq-fourier-channels).

Fourier operators also compare the two ways of absorbing a black strand. For $s\in S$, put 

```latex
d_s^L=p_{ms}^{m}\otimes\operatorname{id}_m,\qquad
 d_s^R=\operatorname{id}_m\otimes p_{sm}^{m}:msm\longrightarrow mm
```

 in the strict diagram category. The first absorbs $s$ to the left, the second to the right. Changing between them gives a Fourier operator on $mm$.


<a id="lem-absorption"></a>


**Lemma 6B.9.** (Moving an absorption) [Source](source.tex#L4110); [PDF p. 37](source.pdf#page=37).


For every $s\in S$, 

```latex
\begin{equation*}
d_s^L=\left(\sum_{x\in A}\chi(\phi(s),x)^{-1}e_x\right)d_s^R,
 \qquad d_s^L(d_s^R)^{-1}=u_1(\phi(s)^{-1}).
\end{equation*}
```


**Proof.**

The fusion relation [Equation 5B.4](#eq-r-mam) gives 

```latex
\text{[D290]}
 =\chi\big(\phi(s),x\big)^{-1}\text{[D291]},
```

 [D290](diagram-index.md#d290); [D291](diagram-index.md#d291)

 or $p_xd_s^L=\chi(\phi(s),x)^{-1}p_xd_s^R$. Multiply by $i_x$ and sum. The definition of the Fourier operator gives the second equality.

*End of proof.*

For $s=a\in A$ this is the expanded absorption comparison 

```latex
\begin{equation*}
\text{[D292]}
 =\sum_x\chi(a,x)^{-1}\text{[D293]}.
\end{equation*}
```

 [D292](diagram-index.md#d292); [D293](diagram-index.md#d293)


<a id="section-6c"></a>

### 6C. An algebra presentation

<!-- Source: source.tex line 4135; PDF page 37. -->


The Fourier operators give a particularly small diagrammatic presentation. Over $\mathbb C$, its abstract algebra relations and ordered basis are those of [[GKRZ20](#bib-gukirozh-twisted), Section 3.1 and Proposition 3.2], with twisting bicharacter $\chi^{-1}$. Here the generators are realized by TY channel operators.


<a id="thm-centralizers"></a>


**Theorem 6C.1.** [Source](source.tex#L4140); [PDF p. 38](source.pdf#page=38).


For $n\ge2$, the local operators of [Equation 6B.1](#eq-fourier-channels) present $B_n=\operatorname{End}(m^n)$ by the relations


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

 [D294](diagram-index.md#d294); [D295](diagram-index.md#d295); [D296](diagram-index.md#d296); [D297](diagram-index.md#d297); [D298](diagram-index.md#d298); [D299](diagram-index.md#d299); [D300](diagram-index.md#d300); [D301](diagram-index.md#d301)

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

Channel orthogonality gives [Equation 6C.2](#eq-u-group), while disjoint supports give [Equation 6C.4](#eq-u-far). For adjacent supports, one Fourier operator shifts the channel seen by the other. The coefficient changes by $\chi(x,y)^{-1}$, giving [Equation 6C.3](#eq-u-near).

The three relations put every word into the ordered form [Equation 6C.5](#eq-u-basis), so the presented algebra has dimension at most $N^{n-1}$.

For generation, put 

```latex
v_j(x)=u_1(x)u_3(x)\cdots u_{2j-1}(x).
```

 By [Equation 6B.4](#eq-path-u-odd), $v_j(x)$ acts by $\chi(x,a_j)$. Hence 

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

 projects onto that root block. There are $N^r$ paths for odd $n$, and $N^{r-1}$ paths in each of the $N$ even root blocks. Hence [Equation 6C.6](#eq-centralizer-blocks) follows, and the total dimension is $N^{n-1}$. The presented algebra therefore has the correct dimension and maps isomorphically onto $\operatorname{End}(m^n)$.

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

 [D302](diagram-index.md#d302)

 The shaded fans denote the chosen trees, with root $m$ or $t\in A$. Gluing the middle trees gives the scalar pairing (cf. [Lemma 5C.2](#lem-trees)) 

```latex
\begin{equation*}
\operatorname{Hom}(m^n,t)\otimes\operatorname{Hom}(t,m^n)\longrightarrow\operatorname{End}(t),
 \qquad P_\lambda\otimes I_\mu\longmapsto
 P_\lambda I_\mu=\delta_{\lambda,\mu}\operatorname{id}_t.
\end{equation*}
```

 The multiplication acts separately on the lower and upper tree indices. This is the sandwich cellular structure, with one scalar algebra at each root, just as in [Section 2](#sec-pointed). The spaces spanned by the upper splitting trees give the simple modules.


<a id="prop-sandwich"></a>


**Proposition 6D.1.** (Sandwich cellular basis) [Source](source.tex#L4241); [PDF p. 39](source.pdf#page=39).


The tree pairs form a sandwich cellular basis of $B_n$ in the sense of [[Tub24](#bib-tu-sandwich-cellular), Definition~2A.3]. Its sandwich cell datum is 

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

[Theorem 5D.3](#thm-presentation) gives the basis. By [Equation 5D.2](#eq-matrix-product),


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


**Remark 6D.3.** [Source](source.tex#L4299); [PDF p. 39](source.pdf#page=39).


This is also a Graham--Lehrer cellular datum [[GL96](#bib-grle-cellular)] for the $k$-linear anti-involution $(E^t_{\mu,\lambda})^\star=E^t_{\lambda,\mu}$. [Equation 6D.2](#eq-sandwich-product) gives $(fg)^\star=g^\star f^\star$ and $\star^2=\operatorname{id}$; triangularity follows as above.


<a id="cor-path-simples"></a>


**Proposition 6D.4.** (Simple modules) [Source](source.tex#L4308); [PDF p. 39](source.pdf#page=39).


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

 For even $n$, these are exactly [Equation 6C.7](#eq-central-root); for odd $n$, $z_m=1$. They distinguish the modules, and [Equation 6C.6](#eq-centralizer-blocks) proves exhaustion. This is the $H$-reduction of [[Tub24](#bib-tu-sandwich-cellular), Theorem~2A.17]: each root has the single simple $H_t$-module $k$. Counting the paths gives the displayed dimensions.

*End of proof.*

The path vector $|\mathbf a\rangle$ in [Lemma 6B.3](#lem-path-action) is $I_\lambda\in L_t$. By [Equation 6B.4](#eq-path-u-odd) and [Equation 6B.5](#eq-path-u-even), odd generators act diagonally (as clocks) and even generators shift $a_j\mapsto x^{-1}a_j$. For even powers, $a_r=t$ stays fixed.

<a id="ai-statement-101"></a>


**Example 6D.5.** (The doubled-up group) [Source](source.tex#L4347); [PDF p. 40](source.pdf#page=40).


For the semigroup in [Example 5A.3](#ex-proper-group-ideal), $N=2$. The red algebras are 

```latex
\operatorname{End}_{\mathcal C_S}(m^{2r+1})\cong\operatorname{Mat}_{2^r}(\mathbb C),\qquad
 \operatorname{End}_{\mathcal C_S}(m^{2r})\cong
 \operatorname{Mat}_{2^{r-1}}(\mathbb C)\oplus\operatorname{Mat}_{2^{r-1}}(\mathbb C),
```

 where $r\geq 1$.

<a id="ai-statement-102"></a>


**Example 6D.6.** (The order-two monoids) [Source](source.tex#L4358); [PDF p. 40](source.pdf#page=40).


For the group $G_2=\{1,g\}$ with $g^2=1$, the red square has two channels, 

```latex
\text{[D303]}\,\text{[D304]}
 =\text{[D305]}+\text{[D306]}.
```

 [D303](diagram-index.md#d303); [D304](diagram-index.md#d304); [D305](diagram-index.md#d305); [D306](diagram-index.md#d306)

 They are orthogonal idempotents: 

```latex
\text{[D307]}\circ\text{[D308]}
 =\delta_{x,y}\text{[D309]},
 \qquad x,y\in\{1,g\}.
```

 [D307](diagram-index.md#d307); [D308](diagram-index.md#d308); [D309](diagram-index.md#d309)

 Thus $B_2\cong k\oplus k$. In general, $B_{2r+1}\cong\operatorname{Mat}_{2^r}(k),\qquad
 B_{2r}\cong\operatorname{Mat}_{2^{r-1}}(k)\oplus\operatorname{Mat}_{2^{r-1}}(k)$.

For the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$, the group ideal is $A=\{e\}$. There is only one red channel, 

```latex
\text{[D310]}\,\text{[D311]}=\text{[D312]},
```

 [D310](diagram-index.md#d310); [D311](diagram-index.md#d311); [D312](diagram-index.md#d312)

 and hence 

```latex
\text{[D313]}\circ\text{[D314]}
 =\text{[D315]}
 =\operatorname{id}_{m^2}.
```

 [D313](diagram-index.md#d313); [D314](diagram-index.md#d314); [D315](diagram-index.md#d315)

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

 [D316](diagram-index.md#d316); [D317](diagram-index.md#d317)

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

 [D318](diagram-index.md#d318)

 The lower tree fuses the pairs through $a$ and $a^{-1}t$ to root $t$; the upper tree splits through $b$ and $b^{-1}t$. Thus $t$ fixes the block, $a$ its column and $b$ its row. Cancelling the middle trees gives [Equation 6E.1](#eq-four-matrix). The $N$ splitting trees $J_a^t$ form a basis of $L_t$.

By [Equation 5B.3](#eq-r-amm), this pair basis agrees with the comb basis. [Lemma 6B.3](#lem-path-action) gives 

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


**Example 6E.3.** (A root projection for $\Z/3\Z$) [Source](source.tex#L4450); [PDF p. 41](source.pdf#page=41).


Use $\chi(g,g)=\zeta=e^{2\pi i/3}$. On four strands put $V=u_1(g)u_3(g)$. It acts by $1,\zeta,\zeta^2$ on the roots $e,g,g^2$, respectively. Thus 

```latex
z_g=\tfrac13(1+\zeta^2V+\zeta V^2)
```

 projects onto root $g$. Its product with $3e_a^{(1)}e_e^{(2)}e_d^{(1)}$ is the matrix unit $J_a^gQ_d^g$ in this $3\times3$ block.

For the order-two Jones/Clifford comparison behind the following path models, see, for example, [[ILZ19](#bib-iolezh-jones)].


<a id="ex-ising-four"></a>


**Example 6E.4.** ($\Z/2\Z$ again) [Source](source.tex#L4466); [PDF p. 41](source.pdf#page=41).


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

 Thus $s_1s_3$ distinguishes the two root blocks, and their central idempotents are $z_1=\tfrac12(1+s_1s_3)$ and $z_g=\tfrac12(1-s_1s_3)$. In the channel basis, [Equation 6E.2](#eq-four-sandwich) gives


<a id="eq-ising-four-product"></a>


```latex
\begin{equation}
\text{[D319]}
 =\frac12\text{[D320]}-\frac12\text{[D321]}.
\end{equation}
```

 [D319](diagram-index.md#d319); [D320](diagram-index.md#d320); [D321](diagram-index.md#d321)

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

 [D322](diagram-index.md#d322); [D323](diagram-index.md#d323); [D324](diagram-index.md#d324)

 The fourth path is $I_{1,g}^t$. Let $P_{x,y}^t$ be the matching fusion map, so $P_{x,y}^tI_{z,w}^t=\delta_{x,z}\delta_{y,w}\operatorname{id}_t$. The root edge is erased when $t=1$.


<a id="lem-z2-six"></a>


**Lemma 6F.1.** [Source](source.tex#L4517); [PDF p. 42](source.pdf#page=42).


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

[Lemma 6B.3](#lem-path-action) gives the diagonal scalars $\chi(g,x)$, $\chi(g,xy)$ and $\chi(g,yt)$ for $s_1,s_3,s_5$. The operators $s_2$ and $s_4$ replace $x$ and $y$ by $gx$ and $gy$, respectively. Four paths to each root give the block decomposition.

*End of proof.*

The even generators change the internal labels and preserve the root: 

```latex
\begin{equation*}
\text{[D325]}=\text{[D326]},\qquad
 \text{[D327]}=\text{[D328]}.
\end{equation*}
```

 [D325](diagram-index.md#d325); [D326](diagram-index.md#d326); [D327](diagram-index.md#d327); [D328](diagram-index.md#d328)

 Also $s_3I_{g,1}^t=-I_{g,1}^t$, while $s_3I_{g,g}^t=I_{g,g}^t$.


<a id="ex-z2-six-unit"></a>


**Example 6F.2.** (A rank-one map on six strands) [Source](source.tex#L4547); [PDF p. 42](source.pdf#page=42).


Consider the three disjoint channel projections 

```latex
\begin{equation*}
D_t=e_1^{(1)}e_1^{(3)}e_t^{(5)}
 =\text{[D329]}
 =I_{1,1}^tP_{1,1}^t.
\end{equation*}
```

 [D329](diagram-index.md#d329)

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


**Proposition 7A.1.** (Local and global duals) [Source](source.tex#L4581); [PDF p. 43](source.pdf#page=43).


For a monoid $S$, neither $m$ nor any $a\in A$ has an ambient dual when $A\subsetneq S$. A black simple $s$ has one exactly when $s\in S^\times$, with dual $s^{-1}$ and the ordinary black pivotal calculus. Thus $\mathcal C_S$ is rigid exactly when $S=A$. For nonunital $S$, $\mathcal C_S$ has no unit with which to define rigidity; $\mathcal C_A$ is rigid with unit $e$.

**Proof.**

A group ideal containing the global $1$ equals $S$. In the proper case, tensoring $m$ or a label of $A$ with any object has no global-unit summand. Evaluation to $1$ is zero and cannot satisfy a snake. For a black label $s$, a nonzero evaluation requires a black summand $t$ with $ts=1$ or $st=1$. In a finite monoid a one-sided inverse is two-sided, so $s$ must be a unit. Conversely its inverse gives [Equation 2F.3](#eq-pointed-bends). The duals in $\mathcal C_A$ are described below.

*End of proof.*

<a id="ai-statement-108"></a>


**Example 7A.2.** (The idempotent monoid: the missing bend) [Source](source.tex#L4600); [PDF p. 43](source.pdf#page=43).


For $E_2=\{1,e\}$ with $e^2=e$, there is one nonunit label, $e$, and its rules are 

```latex
\begin{equation*}
\mu=\text{[D330]},\qquad \Delta=\text{[D331]},\qquad
 \text{[D332]}=\text{[D333]},\qquad
 \text{[D334]}=\text{[D335]}\,\text{[D336]}.
\end{equation*}
```

 [D330](diagram-index.md#d330); [D331](diagram-index.md#d331); [D332](diagram-index.md#d332); [D333](diagram-index.md#d333); [D334](diagram-index.md#d334); [D335](diagram-index.md#d335); [D336](diagram-index.md#d336)

 The associator and multiplication were described in [Section 2](#sec-pointed). But 

```latex
\operatorname{Hom}(e\otimes e,1)=\operatorname{Hom}(1,e\otimes e)=0.
```

 The split and merge have an $e$-leg, which cannot be erased. They therefore give no categorical $e$-loop.

The same point is even more visible in the restricted red extension of [Example 3C.7](#ex-idempotent-restricted). There $A=\{e\}$ and $m^2=e$, so the only possible red bends are 

```latex
\text{[D337]}:e\longrightarrow mm,
 \qquad
 \text{[D338]}:mm\longrightarrow e.
```

 [D337](diagram-index.md#d337); [D338](diagram-index.md#d338)

 These are bends for the local unit $e$, not for the global unit $1$.

For [Example 5A.3](#ex-proper-group-ideal), $mm=e\oplus a$, so $\operatorname{Hom}_{\mathcal C_S}(1,mm)=\operatorname{Hom}_{\mathcal C_S}(mm,1)=0$.

The local red bends are the maps 

```latex
\begin{equation*}
\operatorname{coev}_m^A=\text{[D339]}:e\longrightarrow mm,\qquad
 \operatorname{ev}_m^A=\tau^{-1}\text{[D340]}:mm\longrightarrow e.
\end{equation*}
```

 [D339](diagram-index.md#d339); [D340](diagram-index.md#d340)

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

 [D341](diagram-index.md#d341); [D342](diagram-index.md#d342); [D343](diagram-index.md#d343)

 In each picture, the cup and cap select the $e$-channel. The selected Fourier entry is $\tau$, which cancels the cap factor $\tau^{-1}$.

For the bending calculations, we work in $\mathcal C_A\simeq\operatorname{Add}(\mathcal D(A,\chi,\tau))$ and write $1_A=e$ as $1$. To read the pictures in $\mathcal C_S$, put back the $e$-boundary and local unit comparisons.

<a id="ai-statement-109"></a>


**Remark 7A.3.** [Source](source.tex#L4652); [PDF p. 43](source.pdf#page=43).


Adjunction can be formulated even when no genuine unit object is present. A bicategorical framework for this is developed in [[KMZ22](#bib-komazh-adjunction)]; see also [[Str24](#bib-st-adjunction)] for the corresponding theory of adjunctions in semigroup categories. Our situation is slightly different: the group ideal has its own local unit, while ambient duality is measured against the global unit.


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

 [D344](diagram-index.md#d344); [D345](diagram-index.md#d345); [D346](diagram-index.md#d346); [D347](diagram-index.md#d347); [D348](diagram-index.md#d348); [D349](diagram-index.md#d349)


<a id="lem-snakes"></a>


**Lemma 7B.2.** (Snake identities) [Source](source.tex#L4680); [PDF p. 44](source.pdf#page=44).


The maps [Equation 7B.1](#eq-duality) make $\operatorname{Add}(\mathcal D(A,\chi,\tau))$ rigid.

**Proof.**

For group labels, use [Lemma 2F.4](#lem-pointed-duality). In the skeletal TY model, the two $m$-snakes are 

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

 [D350](diagram-index.md#d350); [D351](diagram-index.md#d351); [D352](diagram-index.md#d352)

 Duals of words reverse their order; duality extends to finite direct sums.

*End of proof.*

The factor on the cap is necessary: with cup $i_1$ and cap $p_1$ the snake would be $\tau\operatorname{id}_m$. The resulting raw loop is 

```latex
\begin{equation*}
\text{[D353]}=\operatorname{ev}_m\operatorname{coev}_m=\tau^{-1}.
\end{equation*}
```

 [D353](diagram-index.md#d353)


<a id="section-7c"></a>

### 7C. The Temperley--Lieb operators

<!-- Source: source.tex line 4711; PDF page 44. -->


We denote by $\mathrm{TL}_n(\delta)$ the usual Temperley--Lieb algebra with parameter $\delta$ and $n$ strands.


<a id="prop-tl"></a>


**Proposition 7C.1.** [Source](source.tex#L4716); [PDF p. 44](source.pdf#page=44).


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

 [D354](diagram-index.md#d354); [D355](diagram-index.md#d355); [D356](diagram-index.md#d356); [D357](diagram-index.md#d357)

 For adjacent generators, resolve the three unit channels and use [Equation 6A.6](#eq-adjacent-diagonal): 

```latex
\text{[D358]}
 =\tau^{-3}\text{[D359]}
 =\frac{\tau^{-3}}N\text{[D360]}
 =\text{[D361]}.
```

 [D358](diagram-index.md#d358); [D359](diagram-index.md#d359); [D360](diagram-index.md#d360); [D361](diagram-index.md#d361)

 Here $N\tau^2=1$. The other sandwich uses the same cancellation with the right pair fixed. Disjoint cup--cap diagrams commute by interchange.

*End of proof.*

With the cup and cap of [Equation 7B.1](#eq-duality), the operators are 

```latex
\begin{equation*}
U_i=\operatorname{id}^{\otimes(i-1)}\otimes\text{[D362]}\otimes\operatorname{id}^{\otimes(n-i-1)}.
\end{equation*}
```

 [D362](diagram-index.md#d362)

 For $N>2$, these operators do not generate the whole endomorphism algebra: already on two strands, $1,U_1$ span a two-dimensional subalgebra of the $N$-dimensional algebra $\operatorname{End}(mm)$.

For the order-four datum [Equation 4E.7](#eq-z4), these two dimensions are $2$ and $4$.

### The order-two case

This is closely related to the familiar Ising/Jones--Clifford picture, see e.g. [[EG23](#bib-evga-ty-potts), [ILZ19](#bib-iolezh-jones)]. Over $\mathbb C$, let $A=G_2=\{1,g\}$ with $g^2=1$, $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$. Put $\delta=\tau^{-1}=\nu\sqrt2$. With the normalization above, the cup is $i_1$, the cap is $\delta p_1$, and $U=\delta e_1$. Hence


<a id="eq-z2-resolution"></a>


```latex
\begin{equation}
\text{[D363]}=\text{[D364]}+\text{[D365]},\qquad
 \text{[D366]}=\text{[D367]}-\delta^{-1}\text{[D368]}.
\end{equation}
```

 [D363](diagram-index.md#d363); [D364](diagram-index.md#d364); [D365](diagram-index.md#d365); [D366](diagram-index.md#d366); [D367](diagram-index.md#d367); [D368](diagram-index.md#d368)

 The raw red loop is 

```latex
\text{[D369]}=\delta.
```

 [D369](diagram-index.md#d369)

 In this case the cup--cap operators already generate the whole red endomorphism algebra. Set $U_i=\delta e_1^{(i)}$. The first two Temperley--Lieb relations take the form 

```latex
\begin{equation*}
\text{[D370]}=\delta\text{[D371]},\qquad
 \text{[D372]}=\text{[D373]}.
\end{equation*}
```

 [D370](diagram-index.md#d370); [D371](diagram-index.md#d371); [D372](diagram-index.md#d372); [D373](diagram-index.md#d373)

 On three strands there is one further relation: 

```latex
\begin{equation*}
\text{[D374]}
 -\delta\left(\text{[D375]}+\text{[D376]}\right)
 +\text{[D377]}+\text{[D378]}=0.
\end{equation*}
```

 [D374](diagram-index.md#d374); [D375](diagram-index.md#d375); [D376](diagram-index.md#d376); [D377](diagram-index.md#d377); [D378](diagram-index.md#d378)

 The last two terms are $U_1U_2$ and $U_2U_1$, respectively. The cups and caps in these drawings have the fixed normalisation of [Equation 7C.3](#eq-z2-resolution).


<a id="prop-z2-tl-quotient"></a>


**Proposition 7C.4.** [Source](source.tex#L4792); [PDF p. 45](source.pdf#page=45).


For $n\ge2$, the algebra $\operatorname{End}(m^n)$ is generated by $U_1,\ldots,U_{n-1}$, subject to the Temperley--Lieb relations [Equation 7C.2](#eq-tl) and the local relations 

```latex
\begin{equation*}
1-\delta(U_i+U_{i+1})+U_iU_{i+1}+U_{i+1}U_i=0
 \qquad(1\le i\le n-2).
\end{equation*}
```

 Its dimension is $2^{n-1}$.

**Proof.**

Put $s_i=e_1^{(i)}-e_{g}^{(i)}=\delta U_i-1$. [Theorem 6C.1](#thm-centralizers), with $x=y=g$, presents $\operatorname{End}(m^n)$ by 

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

 [D379](diagram-index.md#d379); [D380](diagram-index.md#d380); [D381](diagram-index.md#d381); [D382](diagram-index.md#d382); [D383](diagram-index.md#d383)

 The coupon $s$ always acts on the two strands that meet it.


<a id="ex-z2-word"></a>


**Example 7C.5.** (Reducing a word) [Source](source.tex#L4834); [PDF p. 45](source.pdf#page=45).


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

 [D384](diagram-index.md#d384); [D385](diagram-index.md#d385); [D386](diagram-index.md#d386)

 The word is reduced.


<a id="section-7d"></a>

### 7D. Pivotal structures on the local category

<!-- Source: source.tex line 4849; PDF page 46. -->


A pivotal structure makes it possible to turn coupons and close diagrams. For the chosen duality, it is determined by one scalar on $m$.


<a id="prop-pivotal"></a>


**Proposition 7D.1.** [Source](source.tex#L4854); [PDF p. 46](source.pdf#page=46).


For the duality [Equation 7B.1](#eq-duality), the pivotal structures are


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

For the duality [Equation 7B.1](#eq-duality), the tensor comparison $s^*r^*\to(rs)^*$ has the following coefficients on the $t^*$-channel: 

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

 Substituting [Equation 7B.1](#eq-duality) gives [Equation 7D.3](#eq-dimensions). The left dimensions are also $1$ on group labels and $\rho\tau^{-1}$ on $m=m^*$. By semisimplicity it suffices to compare traces on simple identities, so all these structures are spherical.

*End of proof.*

On an $m$-loop, the pivotal factor is drawn as a $\rho$-coupon:


<a id="eq-loop-flag"></a>


```latex
\begin{equation}
\text{[D387]}=\rho\tau^{-1},\qquad\text{[D388]}=1.
\end{equation}
```

 [D387](diagram-index.md#d387); [D388](diagram-index.md#d388)

 Here the cap is $\operatorname{ev}_{m^*}$ and the cup is $\operatorname{coev}_m$. The right evaluation and coevaluation are 

```latex
\begin{equation*}
\widetilde\operatorname{ev}_m=\rho\tau^{-1}p_1,
 \qquad \widetilde\operatorname{coev}_m=\rho i_1.
\end{equation*}
```

 Over $\mathbb C$, for $\tau<0$ the raw loop is $-\sqrt N$; the canonical pivotal flag changes its value to $\sqrt N$.


<a id="rem-separability"></a>


**Remark 7D.5.** (Global dimension and separability) [Source](source.tex#L4910); [PDF p. 46](source.pdf#page=46).


The spherical dimensions give 

```latex
\dim\big(\operatorname{TY}(A,\chi,\tau)\big)=\sum_{a\in A}d_a^2+d_m^2=2N\in k.
```

 A fusion category is called separable when its global dimension is nonzero [[Eti18](#bib-et-faithful-lifting), Introduction]. Here this is equivalent to $2N\ne0$ in $k$. For odd $N$ in characteristic $2$, it is semisimple and rigid but the lifting theorem [[ENO05](#bib-etnios-fusion), Theorem 9.3] does not apply. (Separability here concerns global dimension, independently of whether a braiding is nondegenerate.)

<a id="ai-statement-116"></a>


**Example 7D.6.** (The two loop normalizations for \(\Z/2\Z\)) [Source](source.tex#L4924); [PDF p. 47](source.pdf#page=47).


For the canonical pivotal choice $\rho=\nu$, the raw and spherical red loops are 

```latex
\begin{equation*}
\text{[D389]}=\nu\sqrt2,\qquad
 \text{[D390]}=\sqrt2.
\end{equation*}
```

 [D389](diagram-index.md#d389); [D390](diagram-index.md#d390)

 Thus changing the sign of $\tau$ changes the raw cup--cap loop but not the positive spherical dimension.


<a id="section-7e"></a>

### 7E. Pivotal isotopy and vertex slides

<!-- Source: source.tex line 4935; PDF page 47. -->


<a id="sec-pivotal-isotopy"></a>


We straighten snakes and slide vertices around cups and caps, as in [[RT16](#bib-rotu-symmetric-webs), (18)--(19)]. The chosen vertex bases account for the scalar factors below.


<a id="lem-snakes2"></a>


**Lemma 7E.1.** (Straightening bends) [Source](source.tex#L4941); [PDF p. 47](source.pdf#page=47).


All four snake diagrams straighten to the identity. For the right duality of $m$, 

```latex
\begin{equation*}
\text{[D391]}
 =\rho^2\text{[D392]}
 =\text{[D393]}
 =\text{[D394]}.
\end{equation*}
```

 [D391](diagram-index.md#d391); [D392](diagram-index.md#d392); [D393](diagram-index.md#d393); [D394](diagram-index.md#d394)

 Straightening preserves the edge labels and whether the bend is left or right.

**Proof.**

The left snakes are [Equation 7B.3](#eq-snake-picture), and the corresponding group-labelled snakes use $a^*=a^{-1}$. The right snakes use $\widetilde\operatorname{coev}$ and $\widetilde\operatorname{ev}$; their two flags contribute $\rho^2=1$.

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


**Lemma 7E.2.** (Cup and cap slides) [Source](source.tex#L4977); [PDF p. 47](source.pdf#page=47).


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

 [D395](diagram-index.md#d395); [D396](diagram-index.md#d396); [D397](diagram-index.md#d397); [D398](diagram-index.md#d398)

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

 [D399](diagram-index.md#d399); [D400](diagram-index.md#d400); [D401](diagram-index.md#d401); [D402](diagram-index.md#d402)

 The lower splitting vertices are $i_{r^*,t}^s$ and $i_{t,s^*}^r$, respectively.

**Proof.**

The two cup slides in [Equation 7E.3](#eq-isotopy-cup-slides) give 

```latex
\kappa_L(r,s;t)=\epsilon_r F^{r^*rs;s}_{t,1},
 \qquad
 \kappa_R(r,s;t)
 =\bigl((F^{rss^*;r})^{-1}\bigr)_{t,1}.
```

 The scalar and permutation entries are $1$, while the three-$m$ entry is $\tau$. This gives [Equation 7E.4](#eq-isotopy-coefficients). In the first slide the factor $\epsilon_r$ is already part of the right cup.

Undoing either bend produces a snake, so [Lemma 7E.1](#lem-snakes2) gives the reciprocal coefficients for the cap slides.

*End of proof.*


<a id="ex-isotopy-channel"></a>


**Example 7E.5.** (Bending a channel vertex) [Source](source.tex#L5028); [PDF p. 48](source.pdf#page=48).


The last row of [Equation 7E.4](#eq-isotopy-coefficients) gives, for every $a\in A$, 

```latex
\begin{equation*}
\text{[D403]}
 =\tau\text{[D404]},\qquad
 \text{[D405]}
 =\rho\tau\text{[D406]}.
\end{equation*}
```

 [D403](diagram-index.md#d403); [D404](diagram-index.md#d404); [D405](diagram-index.md#d405); [D406](diagram-index.md#d406)

 Over $\mathbb C$, for $A=G_2$ with $\tau=1/\sqrt2$ and $\rho=1$, both coefficients are $1/\sqrt2$, and the inverse cap slides have coefficient $\sqrt2$. With $\tau=-1/\sqrt2$ and the canonical choice $\rho=-1$, the right and left cup slides instead have coefficients $-1/\sqrt2$ and $1/\sqrt2$, respectively.


<a id="lem-turning-coupons"></a>


**Lemma 7E.6.** (Turning coupons and closing diagrams) [Source](source.tex#L5044); [PDF p. 48](source.pdf#page=48).


Turning a coupon twice gives its double dual. Under the pivotal identifications, 

```latex
\begin{equation*}
\text{[D407]}=\text{[D408]},
 \qquad
 j_Yf=f^{**}j_X
\end{equation*}
```

 [D407](diagram-index.md#d407); [D408](diagram-index.md#d408)

 for every $f:X\to Y$. Hence a full turn preserves the map.

Together with progressive isotopy, interchange, [Lemma 7E.1](#lem-snakes2) and [Lemma 7E.2](#prop-isotopy-slides), coupons may be moved past cups and caps. Bent labels are dualized and the incident edge order is preserved. Sphericality identifies left and right closures.

**Proof.**

The first statement is the naturality of the pivotal structure. Decomposing a turn or closure into snakes and cup or cap slides gives the remaining claims. The scalar factors are those of [Equation 7E.4](#eq-isotopy-coefficients).

*End of proof.*

Loop values are given in [Equation 7D.4](#eq-loop-flag). Crossings require the braiding and framed isotopies of [Section 8](#sec-braiding).

Even though $m^*=m$, the pivotal factors remain. We can see this by rotating a cup.


<a id="prop-cup-rotation"></a>


**Proposition 7E.7.** (Rotation of the unit cup) [Source](source.tex#L5075); [PDF p. 48](source.pdf#page=48).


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

 [D409](diagram-index.md#d409); [D410](diagram-index.md#d410)

 Thus rotation has trace $\rho$ on $\operatorname{Hom}(1,mm)$. Over $\mathbb C$, this is the usual second Frobenius--Schur indicator, and for the canonical pivotal structure $\nu_2(m)=\nu$.

**Proof.**

By the snake identity, $h_{i_1}=\operatorname{id}_m$. Since $m^*=m$ and $j_m^{-1}=\rho\operatorname{id}_m$, the rotated cup is $\rho i_1$. As $\operatorname{Hom}(1,mm)$ is one-dimensional with basis $i_1$, its trace is $\rho$. Over $\mathbb C$, this agrees with the second indicator of [[Shi11](#bib-shi-ty-indicators), Section 2.2].

*End of proof.*

<a id="ai-statement-122"></a>


**Remark 7E.8.** [Source](source.tex#L5105); [PDF p. 48](source.pdf#page=48).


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

 [D411](diagram-index.md#d411); [D412](diagram-index.md#d412)

 Closing only some strands leaves an endomorphism of the remaining positive red power. The channel evaluations and cyclicity therefore apply to $B_n=\operatorname{End}_{\mathcal C_S}(m^n)$, as does the normalized trace below.


<a id="lem-channel-trace"></a>


**Lemma 7F.1.** [Source](source.tex#L5131); [PDF p. 49](source.pdf#page=49).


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

 [D413](diagram-index.md#d413); [D414](diagram-index.md#d414)

 With only the second strand closed, the result belongs to $\operatorname{End}(m)=k\operatorname{id}_m$. If its scalar is $z$, closing the remaining strand gives $zd_m=1$; hence $z=d_m^{-1}$. For a three-strand tree pair the same cyclic cancellation gives 

```latex
\text{[D415]}=\delta_{a,c}\text{[D416]}
 =\delta_{a,c}d_m.
```

 [D415](diagram-index.md#d415); [D416](diagram-index.md#d416)

 The coupons record the pivotal factors in each closure.

*End of proof.*

The partial closure is 

```latex
\begin{equation*}
\text{[D417]}=\frac1{d_m}\text{[D418]}.
\end{equation*}
```

 [D417](diagram-index.md#d417); [D418](diagram-index.md#d418)

 Closing the channel resolution gives $\sum_a\operatorname{tr}_j(e_a)=N=d_m^2$. Taking traces in [Equation 6A.5](#eq-adjacent) gives 

```latex
\begin{equation*}
\operatorname{tr}_j(L_aR_b)=\frac{d_m}{N},\qquad
 \operatorname{tr}_j(L_aR_bL_c)=\delta_{a,c}\frac{d_m}{N}.
\end{equation*}
```


<a id="ai-statement-124"></a>


**Example 7F.2.** (Closing an order-two matrix unit) [Source](source.tex#L5169); [PDF p. 49](source.pdf#page=49).


Work over $\mathbb C$ with the canonical pivotal structure. Take $A=G_2$. For the matrix units, cyclicity contracts the same two trees: 

```latex
\begin{equation*}
\text{[D419]}=0,\qquad
 \text{[D420]}=\text{[D421]}=\sqrt2.
\end{equation*}
```

 [D419](diagram-index.md#d419); [D420](diagram-index.md#d420); [D421](diagram-index.md#d421)

 Thus $\operatorname{tr}(M_{x,y})=\delta_{x,y}\sqrt2$. In particular a nonzero off-diagonal matrix unit can have both square and closure zero.

The four-strand operator in [Equation 6E.5](#eq-ising-four-product) has trace $1/2$: its off-diagonal term contributes zero. On six strands, the maps in [Example 6F.2](#ex-z2-six-unit) satisfy 

```latex
\operatorname{tr}(D_t)=1,\qquad \operatorname{tr}(V_t)=0,\qquad \operatorname{tr}(z_1)=\operatorname{tr}(z_a)=4.
```


<a id="ex-negative-loop"></a>


**Example 7F.3.** (The two loop normalizations) [Source](source.tex#L5188); [PDF p. 50](source.pdf#page=50).


Work over $\mathbb C$. Take $A=\langle g\mid g^3=1\rangle$, $\tau=-1/\sqrt3$ and the canonical pivotal choice $\rho=-1$. Then 

```latex
\text{[D422]}=-\sqrt3,\qquad
 \text{[D423]}=\sqrt3,\qquad
 \text{[D424]}=\frac1{\sqrt3}\text{[D425]}.
```

 [D422](diagram-index.md#d422); [D423](diagram-index.md#d423); [D424](diagram-index.md#d424); [D425](diagram-index.md#d425)

 Closing the last equality gives $1$, the quantum dimension of the $g$-channel. Resolving two straight strands gives $d_m^2=\sum_{a\in A}d_a=3$. The unit-cup rotation is $-i_1$, by [Proposition 7E.7](#prop-cup-rotation). More generally, the canonical dimensions are 

```latex
d(m^{2r})=N^r,\qquad d(m^{2r+1})=N^r\sqrt N,
```

 as one easily sees.


<a id="section-7g"></a>

### 7G. Traces of Fourier operators

<!-- Source: source.tex line 5208; PDF page 50. -->


Divide the trace on $m^n$ by $d_m^n$ so that the identity has value $1$. In the ordered Fourier basis, this normalized trace is particularly simple.


<a id="prop-markov"></a>


**Proposition 7G.1.** (Trace of the ordered basis) [Source](source.tex#L5214); [PDF p. 50](source.pdf#page=50).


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

 [D426](diagram-index.md#d426); [D427](diagram-index.md#d427); [D428](diagram-index.md#d428); [D429](diagram-index.md#d429)

 The penultimate equality uses [Lemma 7F.1](#lem-channel-trace); the last uses character orthogonality and $d_m^2=N$. In an ordered monomial, every earlier coupon acts on the remaining strands, so it factors out of this partial closure. Remove strands from right to left. Each removal contributes $d_m\delta_{x_i,1}$, and the last loop contributes $d_m$. Division by $d_m^n$ proves [Equation 7G.2](#eq-monomial-trace), including $n=1$.

For [Equation 7G.3](#eq-markov), close the final strand of the last channel projector instead. Its bubble contributes $d_m^{-1}$, so the unnormalized closure is $d_m^{-1}\operatorname{tr}_j(f)$. Normalization gives $d_m^{-2}T_n(f)=N^{-1}T_n(f)$.

*End of proof.*

For example, the closure of $e_a^{(1)}e_b^{(2)}e_c^{(3)}$ is $N^{-1}$: in [Equation 6E.2](#eq-four-sandwich), only $t=ac$ contributes to the trace, with coefficient $1/N$. For a general closed word in the $u_i(x)$, order the factors using [Equation 6C.3](#eq-u-near) and then apply [Equation 7G.2](#eq-monomial-trace).

<a id="ai-statement-127"></a>


**Example 7G.4.** (Closing an absorption comparison) [Source](source.tex#L5257); [PDF p. 50](source.pdf#page=50).


For arbitrary $s\in S$, [Lemma 6B.9](#lem-absorption) gives 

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


**Example 7G.5.** (Closures of reduced words) [Source](source.tex#L5275); [PDF p. 51](source.pdf#page=51).


Work over $\mathbb C$ with the canonical pivotal structure. The commutator in [Equation 6B.8](#eq-z3-commutator) is $\zeta\operatorname{id}_{m^3}$, so its closure is $3\sqrt3\,\zeta$. For $A=\mathbb Z/4\mathbb Z$ with the datum [Equation 4E.7](#eq-z4), put $s=u_1(1)$ and $t=u_2(1)$ in additive group notation. Then 

```latex
st=-i\,ts,\qquad sts^{-1}t^{-1}=-i\operatorname{id}_{m^3},\qquad
 \operatorname{tr}(sts^{-1}t^{-1})=-8i.
```

 For the order-two group, [Example 7C.5](#ex-z2-word) has closure $d_m^4=4$, whereas $\operatorname{tr}(s_1s_2s_3)=0$ by [Proposition 7G.1](#prop-markov).


<a id="section-8"></a>

## 8. Braidings, twists and closures

<!-- Source: source.tex line 5289; PDF page 51. -->


<a id="sec-braiding"></a>


Black crossings were already classified in [Section 2F](#sec-semigroup-structures). A crossing involving $m$ must also pass through the absorption and channel vertices.

The local TY braiding classification is due to Siehler [[Sie00](#bib-si-braided-near-group)]; here we classify its extension through $\phi$ to the ambient semigroup category.

<a id="ai-statement-129"></a>


**Example 8.1.** (The idempotent black crossing) [Source](source.tex#L5299); [PDF p. 51](source.pdf#page=51).


For $E_2=\{1,e\}$ with $e^2=e$, the label $e$ cannot bend, but it can cross: 

```latex
\begin{equation*}
\text{[D430]}=\text{[D431]}=\text{[D432]}\,\text{[D433]}.
\end{equation*}
```

 [D430](diagram-index.md#d430); [D431](diagram-index.md#d431); [D432](diagram-index.md#d432); [D433](diagram-index.md#d433)

 Indeed, [Equation 2F.9](#eq-semigroup-hexagon) gives $b(e,e)=b(e,e)^2$, hence $b(e,e)=1$. Thus crossing and duality already separate in the smallest idempotent example.


<a id="section-8a"></a>

### 8A. Crossings and hexagons

<!-- Source: source.tex line 5310; PDF page 51. -->


Our positive crossing has the lower-left strand passing over the lower-right strand. Write $R_{r,s}^u\operatorname{id}_u=p_{sr}^u c_{r,s}i_{rs}^u$ for its coefficient in channel $u$.

An inverse crossing has reversed boundary order and reciprocal channel scalars. A change of vertex bases as in [Lemma 4A.7](#prop-gauge) changes the crossing coefficients by 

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

 [D434](diagram-index.md#d434); [D435](diagram-index.md#d435); [D436](diagram-index.md#d436); [D437](diagram-index.md#d437)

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


An invertible black crossing $st\to ts$ requires $st=ts$, since distinct simples have zero Hom-space. Thus $S$ is commutative. On $\mathcal C_A$, substituting the associators into [Equation 8A.1](#eq-hexagons-with-associators) gives $R_{a,b}^{ab}=\chi(a,b)$ and $R_{b,a}^{ab}=\chi(a,b)^{-1}$. Symmetry of $\chi$ therefore gives $\chi(a,b)^2=1$, whence $\chi(a^2,b)=1$ for every $b$. Nondegeneracy implies $a^2=e$.

For $N>1$, this forces $A$ to be a nontrivial elementary abelian $2$-group. Since $N\ne0$ in $k$, we have $\operatorname{char}k\ne2$, $\chi(a,b)\in\{1,-1\}$ and $F=F^{-1}$.


<a id="section-8b"></a>

### 8B. Quadratic refinements and crossings

<!-- Source: source.tex line 5361; PDF page 52. -->


The mixed hexagons determine the two absorption crossings by the same function $q$. Their compatibility with multiplication is the quadratic refinement identity below. The three-red hexagon will determine one further scalar $\beta$.

<a id="ai-statement-130"></a>


**Definition 8B.1.** [Source](source.tex#L5368); [PDF p. 52](source.pdf#page=52).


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

 Putting $b=a$ in [Equation 8B.2](#eq-q) gives $q(a)^2=\chi(a,a)$.

Refinements exist over $k$. Choose a basis $a_1,\ldots,a_\ell$ of $A$ over $\mathbb F_2$ and scalars $z_i^2=\chi(a_i,a_i)$. Then 

```latex
q\left(\prod_i a_i^{x_i}\right)
 =\prod_i z_i^{x_i}\prod_{i<j}\chi(a_i,a_j)^{x_ix_j},
 \qquad x_i\in\{0,1\},
```

 satisfies [Equation 8B.2](#eq-q). The ratio of two refinements is a character, so there are $|A|$ refinements for fixed $\chi$.


<a id="lem-gauss"></a>


**Lemma 8B.4.** [Source](source.tex#L5391); [PDF p. 52](source.pdf#page=52).


The refinement satisfies $q(a)^4=1$, and 

```latex
\begin{equation*}
\sum_b q(b)\chi(t,b)=\frac{G(q)}{q(t)},\qquad
 G(q^{-1})G(q)=N.
\end{equation*}
```

 In particular [Equation 8B.3](#eq-beta) has two solutions if $\operatorname{char}k\ne2$, and one in characteristic $2$ (where $A=\{e\}$).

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

 [D438](diagram-index.md#d438); [D439](diagram-index.md#d439); [D440](diagram-index.md#d440); [D441](diagram-index.md#d441); [D442](diagram-index.md#d442); [D443](diagram-index.md#d443); [D444](diagram-index.md#d444); [D445](diagram-index.md#d445)


<a id="thm-braid"></a>


**Theorem 8B.5.** (Braiding classification) [Source](source.tex#L5421); [PDF p. 52](source.pdf#page=52).


The category $\mathcal C_S$ admits a braiding precisely when $S$ is commutative and $a^2=e$ for every $a\in A$. All braidings in the fixed normal gauge are parametrized by [Equation 8B.2](#eq-q)--[Equation 8B.3](#eq-beta), with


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

On $\mathcal C_A$, the two absorptions have the same scalar $q$. The other mixed equations give [Equation 8B.2](#eq-q) and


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

 Entry by entry, [Lemma 8B.4](#lem-gauss) gives 

```latex
\begin{equation*}
(FQF)_{a,c}=\tau^2\sum_b q(b)\chi(ac,b)
 =\frac{\tau^2G(q)}{q(ac)}
 =\frac{\tau\beta^2\chi(a,c)}{q(a)q(c)}=(RFR)_{a,c}.
\end{equation*}
```

 Conversely, its $a=c=e$ entry forces [Equation 8B.3](#eq-beta). Substitution for the seven input types other than $mmm$ gives [Equation 8B.2](#eq-q), $q(a)^2=\chi(a,a)$ and [Equation 8B.7](#eq-mixed-hex). This gives the TY crossings of [[Sie00](#bib-si-braided-near-group), Theorem 1.2].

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

 [D446](diagram-index.md#d446); [D447](diagram-index.md#d447)

 Since $L(s)\ne0$, symmetry gives $b(s,t)=\chi(\phi(s),\phi(t))$ for all $s,t\in S$. The other mixed hexagons give 

```latex
\begin{equation*}
\begin{aligned}
 L(st)&=L(s)L(t)\chi\big(\phi(s),\phi(t)\big)^{-1},\quad
 R(st)&=R(s)R(t)\chi\big(\phi(s),\phi(t)\big).
\end{aligned}
\end{equation*}
```

 Set $s=t=e$ to obtain $L(e)=R(e)=1$, then set $t=e$ to obtain $L(s)=L(\phi(s))$ and $R(s)=R(\phi(s))$. Both local values are $q$, proving [Equation 8B.6](#eq-r).

Conversely, for commutative $S$, formula [Equation 8B.6](#eq-r) gives natural invertible crossings with the required ambient boundaries. Under the faithful functor $F_\phi$ every hexagon is a local TY hexagon, hence holds in $\mathcal C_S$. For a monoid, $\phi(1)=e$ gives the unit crossing identities.

*End of proof.*


<a id="ex-ising-hexagon"></a>


**Example 8B.9.** (A hexagon coefficient for $\Z/2\Z$) [Source](source.tex#L5490); [PDF p. 53](source.pdf#page=53).


Work in $\mathcal C_A$ over $\mathbb C$, with $A=G_2=\{1,g\}$ and $g^2=1$. Let $\chi(g,g)=-1$, $\tau=1/\sqrt2$, $q(g)=-i$ and $\beta=e^{-\pi i/8}$. Resolve the two routes through the unit initial and final channels. Their coefficients are 

```latex
\underbrace{\frac12q(1)+\frac12q(g)}_{\text{recouple, cross, recouple}}
 =\frac{1-i}{2}
 =\underbrace{\beta\,\frac1{\sqrt2}\,\beta}_{\text{cross, recouple, cross}}.
```

 These are the $(1,1)$ entries of [Equation 8B.8](#eq-hex-mmm); both intermediate channels contribute.

<a id="ai-statement-134"></a>


**Example 8B.10.** (Crossing a label outside the group ideal) [Source](source.tex#L5504); [PDF p. 53](source.pdf#page=53).


Use the datum of [Example 5A.3](#ex-proper-group-ideal), with $q(a)=-i$ and $\beta=e^{-\pi i/8}$. Since $\phi(s)=a$, 

```latex
\text{[D448]}=-i\text{[D449]}.
```

 [D448](diagram-index.md#d448); [D449](diagram-index.md#d449)

 This crossing is defined in $\mathcal C_S$ even though $m$ has no ambient dual.

<a id="ai-statement-135"></a>


**Example 8B.11.** (The one-channel red crossing) [Source](source.tex#L5513); [PDF p. 53](source.pdf#page=53).


Return to the restricted idempotent extension $e^2=e$, $em=me=m$, $m^2=e$. If $\alpha_{m,m,m}=\tau\operatorname{id}_m$, with $\tau^2=1$, then 

```latex
\text{[D450]}=\beta\text{[D451]},
 \qquad \beta^2=\tau.
```

 [D450](diagram-index.md#d450); [D451](diagram-index.md#d451)

 Crossings involving $e$ or the global unit have coefficient $1$. The red strand is therefore braided, but its local cup still has source $e$, not the global unit $1$.

The order-three data of [Example 4E.5](#ex-z3-recoupling) and the order-four datum [Equation 4E.7](#eq-z4) therefore give unbraided categories: their groups contain elements whose square is not the identity.


<a id="section-8c"></a>

### 8C. Braid matrices

<!-- Source: source.tex line 5530; PDF page 54. -->


Next up:


<a id="prop-braid-matrices"></a>


**Proposition 8C.1.** (Three-strand braid matrices) [Source](source.tex#L5534); [PDF p. 54](source.pdf#page=54).


In the splitting-tree basis $\{I_a^L:m\to m^3\}_{a\in A}$, let $b_1=c_{m,m}\otimes\operatorname{id}_m$ and $b_2=\operatorname{id}_m\otimes c_{m,m}$. Their matrices are 

```latex
\begin{equation*}
(b_1)_{a,c}=\delta_{a,c}\frac{\beta}{q(a)},\qquad
 b_2=F^{-1}RF,\qquad (b_2)_{a,c}=\frac{\tau}{\beta}q(ac).
\end{equation*}
```

 They satisfy the braid relation.

**Proof.**

The first crossing acts on the left pair and contributes $r(a)$. For the second, apply the local projector reduction [Equation 6B.6](#eq-graphical-local-projector) to each crossing channel: 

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

 [D452](diagram-index.md#d452); [D453](diagram-index.md#d453); [D454](diagram-index.md#d454)

 The proof is complete.

*End of proof.*

[Lemma 6B.3](#lem-path-action) and [Lemma 8B.4](#lem-gauss) give 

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

 [D455](diagram-index.md#d455); [D456](diagram-index.md#d456); [D457](diagram-index.md#d457); [D458](diagram-index.md#d458); [D459](diagram-index.md#d459); [D460](diagram-index.md#d460); [D461](diagram-index.md#d461); [D462](diagram-index.md#d462); [D463](diagram-index.md#d463)

 The two mixed resolutions are maps between different words; their vertices record the required absorption maps.

<a id="ai-statement-137"></a>


**Example 8C.2.** (Three-strand braid matrices) [Source](source.tex#L5599); [PDF p. 54](source.pdf#page=54).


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


**Lemma 8C.3.** (A skein calculation) [Source](source.tex#L5611); [PDF p. 55](source.pdf#page=55).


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

 [D464](diagram-index.md#d464); [D465](diagram-index.md#d465); [D466](diagram-index.md#d466); [D467](diagram-index.md#d467); [D468](diagram-index.md#d468); [D469](diagram-index.md#d469)

 The two crossings cancel: 

```latex
\begin{equation*}
\text{[D470]}=\text{[D471]}.
\end{equation*}
```

 [D470](diagram-index.md#d470); [D471](diagram-index.md#d471)


**Proof.**

Substitute $e_1=U/\sqrt2$ and $e_{g}=1-U/\sqrt2$ into $c_{m,m}=\beta(e_1+ie_{g})$ and $c_{m,m}^{-1}=\beta^{-1}(e_1-ie_{g})$. Multiplying the two expressions, the coefficient of $1$ is $1$ and the coefficient of $U$, after using $U^2=\sqrt2U$, is $\frac{i(1+i)-i(1-i)}{\sqrt2}
 +\frac{(1-i)(1+i)}2\sqrt2=0$.

*End of proof.*


<a id="ex-z2-braid-square"></a>


**Example 8C.4.** (Two crossings change a channel) [Source](source.tex#L5638); [PDF p. 55](source.pdf#page=55).


Let $b_i$ be the positive crossing on positions $i,i+1$. Since the square of its $g$-channel scalar is $-\beta^2$, 

```latex
\begin{equation*}
\text{[D472]}
 =\beta^2\bigg(\text{[D473]}-\text{[D474]}\bigg),
 \qquad b_i^2=\beta^2s_i.
\end{equation*}
```

 [D472](diagram-index.md#d472); [D473](diagram-index.md#d473); [D474](diagram-index.md#d474)

 On three strands, $s_2$ exchanges the two left-comb channels. Thus 

```latex
\begin{equation*}
\text{[D475]}=\beta^2\text{[D476]},\qquad
 \text{[D477]}=\beta^2\text{[D478]}.
\end{equation*}
```

 [D475](diagram-index.md#d475); [D476](diagram-index.md#d476); [D477](diagram-index.md#d477); [D478](diagram-index.md#d478)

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

 For a monoid require $\theta_1=\operatorname{id}_1$. Balancing also forces $\theta_e=\operatorname{id}_e$ without a global unit. Draw a positive full twist as a $\theta$-coupon. On a simple channel $u\subset r\otimes s$, naturality and [Equation 8D.1](#eq-balance) give 

```latex
\begin{equation*}
\text{[D479]}
 =
\text{[D480]}.
\end{equation*}
```

 [D479](diagram-index.md#d479); [D480](diagram-index.md#d480)

 Its scalar form is $\theta_u=\theta_r\theta_sR_{r,s}^uR_{s,r}^u$.


<a id="prop-twists"></a>


**Proposition 8D.2.** (Balancing and ribbon structures) [Source](source.tex#L5677); [PDF p. 55](source.pdf#page=55).


For $N>1$, each ambient braiding $(q,\beta)$ admits exactly two balancing twists: 

```latex
\begin{equation*}
\theta_s=\chi\big(\phi(s),\phi(s)\big)\operatorname{id}_s\quad(s\in S),\qquad
 \theta_m=\rho\beta^{-1}\operatorname{id}_m,\qquad\rho^2=1.
\end{equation*}
```

 Their restrictions to $\mathcal C_A$ are ribbon and induce the local pivotal structures [Equation 7D.2](#eq-pivotal). If $S$ is a monoid, $\mathcal C_S$ is ribbon exactly when $S=A$. For nonunital $S$, the ribbon assertion concerns only $\mathcal C_A$. Over $\mathbb C$, the local pivotal choice with positive dimensions has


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

Every simple of $\mathcal C_A$ is self-dual. Its duality is $k$-linear, so $(\lambda\operatorname{id}_X)^*=\lambda\operatorname{id}_{X^*}$ and $\theta_{X^*}=(\theta_X)^*$. These restrictions are ribbon. [Proposition 7A.1](#prop-ambient-duals) gives the ambient rigidity obstruction.

Using the notation of [Section 7](#sec-duality), we identify the pivotal structure via the Drinfeld map 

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

 For $a$, we obtain $u_a=\chi(a,a)\operatorname{id}_a$. Since $j_X=u_X\theta_X$, this gives $j_a=1,j_m=\rho$. The canonical choice follows from [Proposition 7D.1](#prop-pivotal).

*End of proof.*

The twist relations are 

```latex
\begin{equation*}
\text{[D481]}=\chi\big(\phi(s),\phi(s)\big)\text{[D482]},\qquad
 \text{[D483]}=\rho\beta^{-1}\text{[D484]}.
\end{equation*}
```

 [D481](diagram-index.md#d481); [D482](diagram-index.md#d482); [D483](diagram-index.md#d483); [D484](diagram-index.md#d484)

 The Drinfeld map in $\mathcal C_A$ has output $m^{**}=m$: 

```latex
\begin{equation*}
\text{[D485]}
 =\beta\text{[D486]}.
\end{equation*}
```

 [D485](diagram-index.md#d485); [D486](diagram-index.md#d486)

 Closing the second strand of a red crossing gives the twist:


<a id="lem-positive-curl"></a>


**Lemma 8D.4.** (Positive curl) [Source](source.tex#L5743); [PDF p. 56](source.pdf#page=56).


For either local pivotal choice, the partial closure lies in $\operatorname{End}_{\mathcal C_S}(m)$ and satisfies 

```latex
\begin{equation*}
\operatorname{ptr}_{2,j}(c_{m,m})=\theta_m
 =\rho\beta^{-1}\operatorname{id}_m.
\end{equation*}
```


**Proof.**

Resolve the crossing and apply [Lemma 7F.1](#lem-channel-trace): 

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

 [D487](diagram-index.md#d487); [D488](diagram-index.md#d488); [D489](diagram-index.md#d489); [D490](diagram-index.md#d490); [D491](diagram-index.md#d491)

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

 [D492](diagram-index.md#d492); [D493](diagram-index.md#d493); [D494](diagram-index.md#d494); [D495](diagram-index.md#d495)


<a id="ex-z2-full-twist"></a>


**Example 8D.6.** (The three-strand full twist) [Source](source.tex#L5809); [PDF p. 57](source.pdf#page=57).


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

 Since $(s_1+s_2)^2=2$, squaring [Equation 8D.7](#eq-z2-braid-triple) gives $i\beta^6=\beta^2$, because $\beta^4=-i$. Diagrammatically, 

```latex
\begin{equation*}
\text{[D496]}=\beta^2\text{[D497]}.
\end{equation*}
```

 [D496](diagram-index.md#d496); [D497](diagram-index.md#d497)

 Balancing gives the same answer: every summand of $m^3$ is $m$, so the full twist acts by $\theta_m/\theta_m^3=\beta^2$, with the denominator accounting for the three individual ribbon twists.

<a id="ai-statement-143"></a>


**Example 8D.8.** (The one-channel case) [Source](source.tex#L5833); [PDF p. 57](source.pdf#page=57).


For $A=\{e\}$, a braiding still requires $S$ commutative. The hexagons give $b(s,t)=L(s)=R(s)=1$, $q(e)=1$, $\beta^2=\tau$, $\tau^2=1$ and $\theta_m=\rho\beta^{-1}$ with $\rho^2=1$. There are two choices of $\beta$ and of $\rho$ outside characteristic $2$; in characteristic $2$, $\tau=\beta=\rho=1$. For $E_2=\{1,e\}$ with $e^2=e$ and $mm=e$, the category is braided and balanced; its red cup has source $e$, so it is not ribbon.

<a id="ai-statement-144"></a>


**Example 8D.9.** (The trivial group) [Source](source.tex#L5843); [PDF p. 57](source.pdf#page=57).


Work over $\mathbb C$ and take $S=A=\{1\}$. Then $m^2=1$ and $m$ is invertible. Here $\tau=\nu=\pm1$, $F=(\tau)$, $q(1)=1$ and $\beta^2=\tau$. The canonical twist is $\theta_m=\tau\beta^{-1}=\beta$. Thus $\tau=1$ gives $\beta=\pm1$, whereas $\tau=-1$ gives $\beta=\pm i$. The latter choices have $c_{m,m}^2=-1$. In particular, the factor $\nu$ in [Equation 8D.3](#eq-canonical-twist) is necessary even in this case.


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

 [D498](diagram-index.md#d498); [D499](diagram-index.md#d499); [D500](diagram-index.md#d500); [D501](diagram-index.md#d501); [D502](diagram-index.md#d502); [D503](diagram-index.md#d503); [D504](diagram-index.md#d504); [D505](diagram-index.md#d505)


An object is *transparent* if its double crossing with every object is the identity.


<a id="prop-hopf"></a>


**Proposition 8E.2.** [Source](source.tex#L5867); [PDF p. 58](source.pdf#page=58).


Choose $\rho^2=1$ and let $S_{X,Y}=\operatorname{tr}(c_{Y,X}c_{X,Y})$, the unnormalized Hopf link value. Then 

```latex
\begin{equation*}
S_{a,b}=1,\qquad S_{a,m}=S_{m,a}=d_m\chi(a,a),\qquad
 S_{m,m}=\beta^2\sum_{a\in A}\chi(a,a).
\end{equation*}
```

 The last sum is $N$ if $\chi$ is alternating, and is $0$ otherwise. An invertible label $a$ is transparent precisely when $\chi(a,a)=1$.

**Proof.**

Close the three relations [Equation 8E.1](#eq-monodromy-pictures). The trace of each $e_a$ is $1$, whereas the trace of $\operatorname{id}_{am}$ is $d_m$. The character $a\mapsto\chi(a,a)$ sums to $N$ if trivial and to zero otherwise. An invertible object has trivial monodromy with all invertibles. Its transparency is therefore determined by monodromy with $m$, as in the middle relation of [Equation 8E.1](#eq-monodromy-pictures).

*End of proof.*

Writing $D_{X,Y}=c_{Y,X}c_{X,Y}$, the closure is 

```latex
\begin{equation*}
\text{[D506]}
 =S_{X,Y}.
\end{equation*}
```

 [D506](diagram-index.md#d506)

 The return strands are duals; the coupons are $j_X,j_Y$.

For $A=G_2=\{1,g\}$ with $\tau=1/\sqrt2$, take $\rho=1$.

<a id="ai-statement-146"></a>


**Example 8E.3.** (The Hopf link matrix) [Source](source.tex#L5896); [PDF p. 58](source.pdf#page=58).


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

 [D507](diagram-index.md#d507); [D508](diagram-index.md#d508); [D509](diagram-index.md#d509)


<a id="prop-torus"></a>


**Proposition 8F.1.** [Source](source.tex#L5916); [PDF p. 59](source.pdf#page=59).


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


**Example 8F.3.** (From a crossing to the zero-framed unknot) [Source](source.tex#L5956); [PDF p. 59](source.pdf#page=59).


Work over $\mathbb C$. For the Ising choice in [Example 8B.9](#ex-ising-hexagon), use the canonical pivotal structure $\rho=1$. Close a single positive crossing and resolve its two channels: 

```latex
\begin{equation*}
\begin{aligned}
 \text{[D510]}
 &=\beta\left(\text{[D511]}+i\text{[D512]}\right)\\[1ex]
 &=\beta(1+i)=\sqrt2e^{\pi i/8}.
\end{aligned}
\end{equation*}
```

 [D510](diagram-index.md#d510); [D511](diagram-index.md#d511); [D512](diagram-index.md#d512)

 This local ribbon closure is an unknot with framing $+1$. Remove that framing by the inverse twist scalar: 

```latex
e^{-\pi i/8}\text{[D513]}=\sqrt2=\text{[D514]}.
```

 [D513](diagram-index.md#d513); [D514](diagram-index.md#d514)

 The zero-framed unknot has value $d_m=\sqrt2$, or $1$ after division by $d_m$.

For the order-two datum $q(g)=-i$, $\beta=e^{-\pi i/8}$, take $\rho=1$. The pivotal coupons are then identities.


<a id="lem-z2-closure"></a>


**Lemma 8F.4.** [Source](source.tex#L5980); [PDF p. 59](source.pdf#page=59).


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


**Example 8F.5.** (Hopf and trefoil closures) [Source](source.tex#L5993); [PDF p. 59](source.pdf#page=59).


For two crossings, the two channels cancel: 

```latex
\begin{equation*}
\text{[D515]}
 =\beta^2\left(\text{[D516]}-\text{[D517]}\right)
 =\beta^2(1-1)=0.
\end{equation*}
```

 [D515](diagram-index.md#d515); [D516](diagram-index.md#d516); [D517](diagram-index.md#d517)

 This is the Hopf link with both components labelled $m$. The one- and three-crossing closures give 

```latex
\begin{equation*}
\text{[D518]}=\sqrt2\,e^{\pi i/8},\qquad
 \text{[D519]}=\sqrt2\,e^{-5\pi i/8}.
\end{equation*}
```

 [D518](diagram-index.md#d518); [D519](diagram-index.md#d519)

 The first is a framing-$1$ unknot, with value $\theta_m d_m=\sqrt2e^{\pi i/8}$. The second is a framing-$3$ trefoil; removing the framing gives 

```latex
\begin{equation*}
\theta_m^{-3}\text{[D520]}
 =e^{-3\pi i/8}\sqrt2e^{-5\pi i/8}=-\sqrt2.
\end{equation*}
```

 [D520](diagram-index.md#d520)

 Dividing by the unknot value gives $-1$.

Four crossings give two components with linking number $2$ and zero self-framing. The two channels add: 

```latex
\begin{equation*}
\text{[D521]}
 =\beta^4\left(\text{[D522]}+\text{[D523]}\right)
 =-2i.
\end{equation*}
```

 [D521](diagram-index.md#d521); [D522](diagram-index.md#d522); [D523](diagram-index.md#d523)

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


**Lemma 8G.1.** [Source](source.tex#L6039); [PDF p. 60](source.pdf#page=60).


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

For a diagonal term use $x_j\mathbin{\oplus}y_j=x_j+y_j-2x_jy_j$ to see that its contribution to $q(x+y)/(q(x)q(y))$ is $(-1)^{B_{jj}x_jy_j}$. An off-diagonal term contributes $(-1)^{B_{jk}(x_jy_k+x_ky_j)}$. Their product is $(-1)^{x^{\mathsf T}By}$, and the $\ell$-term is a character. Thus every displayed function is a refinement. Conversely the ratio of two refinements is a character of $A$, hence has the form $(-1)^{\ell^{\mathsf T}x}$. [Lemma 8B.4](#lem-gauss) gives the two square roots for $\beta$.

*End of proof.*

This counts refinements with fixed labels and normal basis. Isometries of $(A,\chi)$ may identify braided equivalence classes.

For $A=(\mathbb Z/2\mathbb Z)^2$, order the labels as $(0,e_1,e_2,e_1+e_2)$.


<a id="ex-v4-alt"></a>


**Example 8G.2.** (Alternating bicharacter) [Source](source.tex#L6068); [PDF p. 60](source.pdf#page=60).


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


**Example 8G.3.** (Nonalternating bicharacter) [Source](source.tex#L6095); [PDF p. 61](source.pdf#page=61).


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

 We have $S_{m,m}=0$. The nontrivial invertible $e_1+e_2$ is transparent, so the category is degenerate. The mixed recoupling also differs from [Example 8G.2](#ex-v4-alt): $\chi(e_1,e_1)=-1$, whereas $\chi(a,a)=1$ for every $a$ in the alternating case.

The Hopf link distinguishes these three crossing choices, while the trefoil does not. With $\nu=1$, [Equation 8F.2](#eq-torus-values) gives:

| $q$ in the order $(0,e_1,e_2,e_1+e_2)$ | $\beta$ | $H_2$ | $H_4$ | zero-framed trefoil |
| --- | --- | --- | --- | --- |
| $(1,1,1,-1)$ | $1$ | $4$ | $4$ | $2$ |
| $(1,-1,-1,-1)$ | $i$ | $-4$ | $4$ | $2$ |
| $(1,i,i,-1)$ | $e^{\pi i/4}$ | $0$ | $-4$ | $2$ |

For example, in the second row $H_3=i^3(1-1-1-1)=2i$ and $\theta_m=-i$, so $\theta_m^{-3}H_3=2$. In the last row, $H_4=(e^{\pi i/4})^4\sum_a1=-4$. Since $\beta^8=1$ in all three rows, the trefoil value is $2$ throughout.


<a id="references"></a>

## References

<a id="bib-ba-fusion-diagrams"></a>

### [Bar16] `Ba-fusion-diagrams`

```latex
B.~Bartlett.
\newblock Fusion categories via string diagrams.
\newblock {\em Commun. Contemp. Math.}, 18(5):1550080, 2016.
\newblock \url{https://arxiv.org/abs/1502.02882}, \href
{https://doi.org/10.1142/S0219199715500807}
{\path{doi:10.1142/S0219199715500807}}.
```

[Link 1](https://arxiv.org/abs/1502.02882) | [Link 2](https://doi.org/10.1142/S0219199715500807)

<a id="bib-br"></a>

### [Bra37] `Br`

```latex
R.~Brauer.
\newblock On algebras which are connected with the semisimple continuous groups.
\newblock {\em Ann. of Math. (2)}, 38(4):857--872, 1937.
\newblock \href{https://doi.org/10.2307/1968843}
{\path{doi:10.2307/1968843}}.
```

[Link 1](https://doi.org/10.2307/1968843)

<a id="bib-caotu-ty-code"></a>

### [CaT26] `CaoTu-TY-code`

```latex
S.~Cao and D.~Tubbenhauer.
\newblock Code and more for the paper \emph{The Tambara--Yamagami calculus
and finite semigroups}.
\newblock 2026. Accessed 10.Dec.2026.
\newblock \url{https://github.com/dtubbenhauer/TY}.
```

[Link 1](https://github.com/dtubbenhauer/TY)

<a id="bib-cele-cohomology-monoids"></a>

### [CL24] `CeLe-cohomology-monoids`

```latex
A.~M.~Cegarra and J.~Leech.
\newblock {\em The Cohomology of Monoids}.
\newblock RSME Springer Series, vol.~12.
\newblock Springer, Cham, 2024.
\newblock \url{https://link.springer.com/book/10.1007/978-3-031-50258-3},
\href{https://doi.org/10.1007/978-3-031-50258-3}
{\path{doi:10.1007/978-3-031-50258-3}}.
```

[Link 1](https://link.springer.com/book/10.1007/978-3-031-50258-3) | [Link 2](https://doi.org/10.1007/978-3-031-50258-3)

<a id="bib-chzh-reconstruction"></a>

### [CZ20] `ChZh-reconstruction`

```latex
H.-X.~Chen and Y.~Zhang.
\newblock Reconstruction of tensor categories from their structure invariants.
\newblock {\em Bull. Belg. Math. Soc. Simon Stevin}, 27(2):245--279, 2020.
\newblock \url{https://arxiv.org/abs/1802.00969},
\href{https://doi.org/10.36045/bbms/1594346417}
{\path{doi:10.36045/bbms/1594346417}}.
```

[Link 1](https://arxiv.org/abs/1802.00969) | [Link 2](https://doi.org/10.36045/bbms/1594346417)

<a id="bib-clpr-semigroups"></a>

### [CP61] `ClPr-semigroups`

```latex
A.~H. Clifford and G.~B. Preston.
\newblock {\em The Algebraic Theory of Semigroups, Volume I}, volume 7 of
{\em Mathematical Surveys}.
\newblock American Mathematical Society, 1961.
\newblock \href
{https://doi.org/10.1090/surv/007.1}
{\path{doi:10.1090/surv/007.1}}.
```

[Link 1](https://doi.org/10.1090/surv/007.1)

<a id="bib-cotu-mobius"></a>

### [CT26] `CoTu-mobius`

```latex
D.~W.~Collison and D.~Tubbenhauer. 
\newblock M{\"o}bius strip diagram algebras. 
\newblock 2026. 
\newblock \url{https://arxiv.org/abs/2602.11591}.
```

[Link 1](https://arxiv.org/abs/2602.11591)

<a id="bib-detu-dicyclic"></a>

### [DT24] `DeTu-dicyclic`

```latex
P.~DeBello and D.~Tubbenhauer.
\newblock Diagrammatics for dicyclic groups.
\newblock 2024.
\newblock \url{https://arxiv.org/abs/2412.12376}, \href
{https://doi.org/10.48550/arXiv.2412.12376}
{\path{doi:10.48550/arXiv.2412.12376}}.
```

[Link 1](https://arxiv.org/abs/2412.12376) | [Link 2](https://doi.org/10.48550/arXiv.2412.12376)

<a id="bib-et-faithful-lifting"></a>

### [Eti18] `Et-faithful-lifting`

```latex
P.~Etingof.
\newblock On faithfulness of the lifting for {H}opf algebras and fusion categories.
\newblock {\em Algebra Number Theory}, 12:551--569, 2018.
\newblock \url{https://arxiv.org/abs/1704.07855}, \href
{https://doi.org/10.2140/ant.2018.12.551}
{\path{doi:10.2140/ant.2018.12.551}}.
```

[Link 1](https://arxiv.org/abs/1704.07855) | [Link 2](https://doi.org/10.2140/ant.2018.12.551)

<a id="bib-etgenios-tensor-categories"></a>

### [EGNO15] `EtGeNiOs-tensor-categories`

```latex
P.~Etingof, S.~Gelaki, D.~Nikshych, and V.~Ostrik.
\newblock {\em Tensor categories}, volume 205 of
{\em Mathematical Surveys and Monographs}.
\newblock American Mathematical Society, Providence, RI, 2015.
\newblock \href
{https://doi.org/10.1090/surv/205}
{\path{doi:10.1090/surv/205}}.
```

[Link 1](https://doi.org/10.1090/surv/205)

<a id="bib-etnios-fusion"></a>

### [ENO05] `EtNiOs-fusion`

```latex
P.~Etingof, D.~Nikshych, and V.~Ostrik.
\newblock On fusion categories.
\newblock {\em Ann. of Math. (2)}, 162(2):581--642, 2005.
\newblock \url{https://arxiv.org/abs/math/0203060}, \href
{https://doi.org/10.4007/annals.2005.162.581}
{\path{doi:10.4007/annals.2005.162.581}}.
```

[Link 1](https://arxiv.org/abs/math/0203060) | [Link 2](https://doi.org/10.4007/annals.2005.162.581)

<a id="bib-etos-finite-tensor"></a>

### [EO04] `EtOs-finite-tensor`

```latex
P.~Etingof and V.~Ostrik.
\newblock Finite tensor categories.
\newblock {\em Mosc. Math. J.}, 4(3):627--654, 2004.
\newblock \url{https://arxiv.org/abs/math/0301027}, \href
{https://doi.org/10.17323/1609-4514-2004-4-3-627-654}
{\path{doi:10.17323/1609-4514-2004-4-3-627-654}}.
```

[Link 1](https://arxiv.org/abs/math/0301027) | [Link 2](https://doi.org/10.17323/1609-4514-2004-4-3-627-654)

<a id="bib-etpe-rigidity"></a>

### [EP26] `EtPe-rigidity`

```latex
P.~Etingof and D.~Penneys.
\newblock Rigidity of non-negligible objects of moderate growth in braided categories.
\newblock {\em Forum Math. Pi}, 14:e7, 2026.
\newblock \url{https://arxiv.org/abs/2412.17681},
\href{https://doi.org/10.1017/fmp.2025.10020}
{\path{doi:10.1017/fmp.2025.10020}}.
```

[Link 1](https://arxiv.org/abs/2412.17681) | [Link 2](https://doi.org/10.1017/fmp.2025.10020)

<a id="bib-evga-near-group-doubles"></a>

### [EG14] `EvGa-near-group-doubles`

```latex
D.~E. Evans and T.~Gannon.
\newblock Near-group fusion categories and their doubles.
\newblock {\em Adv. Math.}, 255:586--640, 2014.
\newblock \url{https://arxiv.org/abs/1208.1500}, \href
{https://doi.org/10.1016/j.aim.2013.12.014}
{\path{doi:10.1016/j.aim.2013.12.014}}.
```

[Link 1](https://arxiv.org/abs/1208.1500) | [Link 2](https://doi.org/10.1016/j.aim.2013.12.014)

<a id="bib-evga-ty-potts"></a>

### [EG23] `EvGa-TY-Potts`

```latex
D.~E. Evans and T.~Gannon.
\newblock {T}ambara--{Y}amagami, loop groups, bundles and {KK}-theory.
\newblock {\em Adv. Math.}, 421:109002, 2023.
\newblock \url{https://arxiv.org/abs/2003.09672}, \href
{https://doi.org/10.1016/j.aim.2023.109002}
{\path{doi:10.1016/j.aim.2023.109002}}.
```

[Link 1](https://arxiv.org/abs/2003.09672) | [Link 2](https://doi.org/10.1016/j.aim.2023.109002)

<a id="bib-grle-cellular"></a>

### [GL96] `GrLe-cellular`

```latex
J.~J. Graham and G.~I. Lehrer.
\newblock Cellular algebras.
\newblock {\em Invent. Math.}, 123:1--34, 1996.
\newblock \href
{https://doi.org/10.1007/BF01232365}
{\path{doi:10.1007/BF01232365}}.
```

[Link 1](https://doi.org/10.1007/BF01232365)

<a id="bib-gr-structure-semigroups"></a>

### [Gre51] `Gr-structure-semigroups`

```latex
J.~A. Green.
\newblock On the structure of semigroups.
\newblock {\em Ann. of Math. (2)}, 54(1):163--172, 1951.
\newblock \href
{https://doi.org/10.2307/1969317}
{\path{doi:10.2307/1969317}}.
```

[Link 1](https://doi.org/10.2307/1969317)

<a id="bib-gukirozh-twisted"></a>

### [GKRZ20] `GuKiRoZh-twisted`

```latex
P.~Gustafson, A.~Kimball, E.~C. Rowell, and Q.~Zhang.
\newblock Braid group representations from twisted tensor products of algebras.
\newblock {\em Peking Math. J.}, 3(2):103--130, 2020.
\newblock \url{https://arxiv.org/abs/1906.08153}, \href
{https://doi.org/10.1007/s42543-020-00023-5}
{\path{doi:10.1007/s42543-020-00023-5}}.
```

[Link 1](https://arxiv.org/abs/1906.08153) | [Link 2](https://doi.org/10.1007/s42543-020-00023-5)

<a id="bib-hara-partition-algebras"></a>

### [HR05] `HaRa-partition-algebras`

```latex
T.~Halverson and A.~Ram.
\newblock Partition algebras.
\newblock {\em European J. Combin.}, 26(6):869--921, 2005.
\newblock \url{https://arxiv.org/abs/math/0401314}, \href{https://doi.org/10.1016/j.ejc.2004.06.005}{\path{doi:10.1016/j.ejc.2004.06.005}}.
```

[Link 1](https://arxiv.org/abs/math/0401314) | [Link 2](https://doi.org/10.1016/j.ejc.2004.06.005)

<a id="bib-hetu-affine-diagram"></a>

### [HT25] `HeTu-affine-diagram`

```latex
D.~He and D.~Tubbenhauer.
\newblock Affine diagram categories, algebras and monoids.
\newblock 2025.
\newblock \url{https://arxiv.org/abs/2512.05510}.
```

[Link 1](https://arxiv.org/abs/2512.05510)

<a id="bib-hepete-planar"></a>

### [HPT23] `HePeTe-planar`

```latex
A.~Henriques, D.~Penneys, and J.~Tener.
\newblock Planar algebras in braided tensor categories.
\newblock {\em Mem. Amer. Math. Soc.}, 282(1392), 2023.
\newblock \url{https://arxiv.org/abs/1607.06041}, \href
{https://doi.org/10.1090/memo/1392}
{\path{doi:10.1090/memo/1392}}.
```

[Link 1](https://arxiv.org/abs/1607.06041) | [Link 2](https://doi.org/10.1090/memo/1392)

<a id="bib-iolezh-jones"></a>

### [ILZ19] `IoLeZh-Jones`

```latex
K.~Iohara, G.~I. Lehrer, and R.~B. Zhang.
\newblock Temperley--Lieb algebras at roots of unity, a fusion category and the Jones quotient.
\newblock {\em Math. Res. Lett.}, 26(1):121--158, 2019.
\newblock \url{https://arxiv.org/abs/1707.01196}, \href
{https://doi.org/10.4310/MRL.2019.v26.n1.a8}
{\path{doi:10.4310/MRL.2019.v26.n1.a8}}.
\newblock Earlier version: {\em The Jones quotients of the Temperley--Lieb algebras},
\url{https://arxiv.org/abs/1702.08128}.
```

[Link 1](https://arxiv.org/abs/1707.01196) | [Link 2](https://doi.org/10.4310/MRL.2019.v26.n1.a8) | [Link 3](https://arxiv.org/abs/1702.08128)

<a id="bib-jali-planar-para"></a>

### [JL17] `JaLi-planar-para`

```latex
A.~Jaffe and Z.~Liu.
\newblock Planar para algebras, reflection positivity.
\newblock {\em Comm. Math. Phys.}, 352(1):95--133, 2017.
\newblock \url{https://arxiv.org/abs/1602.02662}, \href
{https://doi.org/10.1007/s00220-016-2779-4}
{\path{doi:10.1007/s00220-016-2779-4}}.
```

[Link 1](https://arxiv.org/abs/1602.02662) | [Link 2](https://doi.org/10.1007/s00220-016-2779-4)

<a id="bib-jost-tensor-calculus"></a>

### [JS91] `JoSt-tensor-calculus`

```latex
A.~Joyal and R.~Street.
\newblock The geometry of tensor calculus, {I}.
\newblock {\em Adv. Math.}, 88(1):55--112, 1991.
\newblock \href
{https://doi.org/10.1016/0001-8708(91)90003-P}
{\path{doi:10.1016/0001-8708(91)90003-P}}.
```

[Link 1](https://doi.org/10.1016/0001-8708(91)90003-P)

<a id="bib-khovanov-monoidal-2024"></a>

### [KST24] `khovanov-monoidal-2024`

```latex
M.~Khovanov, M.~Sitaraman, and D.~Tubbenhauer.
\newblock Monoidal categories, representation gap and cryptography.
\newblock {\em Trans. Amer. Math. Soc. Ser. B}, 11:329--395, 2024.
\newblock \url{https://arxiv.org/abs/2201.01805}, \href{https://doi.org/10.1090/btran/151}{\path{doi:10.1090/btran/151}}.
```

[Link 1](https://arxiv.org/abs/2201.01805) | [Link 2](https://doi.org/10.1090/btran/151)

<a id="bib-komazh-adjunction"></a>

### [KMZ22] `KoMaZh-adjunction`

```latex
H.~Ko, V.~Mazorchuk, and X.~Zhang.
\newblock Adjunction in the absence of identity.
\newblock {\em Appl. Categ. Structures}, 30:123--172, 2022.
\newblock \url{https://arxiv.org/abs/2003.04610},
\href{https://doi.org/10.1007/s10485-021-09652-y}
{\path{doi:10.1007/s10485-021-09652-y}}.
```

[Link 1](https://arxiv.org/abs/2003.04610) | [Link 2](https://doi.org/10.1007/s10485-021-09652-y)

<a id="bib-ku-spiders"></a>

### [Kup96] `Ku-spiders`

```latex
G.~Kuperberg.
\newblock Spiders for rank 2 {L}ie algebras.
\newblock {\em Comm. Math. Phys.}, 180(1):109--151, 1996.
\newblock \url{https://arxiv.org/abs/q-alg/9712003}, \href
{https://doi.org/10.1007/BF02101184}
{\path{doi:10.1007/BF02101184}}.
```

[Link 1](https://arxiv.org/abs/q-alg/9712003) | [Link 2](https://doi.org/10.1007/BF02101184)

<a id="bib-last-skew-monoidal"></a>

### [LS14] `LaSt-skew-monoidal`

```latex
S.~Lack and R.~Street.
\newblock Triangulations, orientals, and skew monoidal categories.
\newblock {\em Adv. Math.}, 258:351--396, 2014.
\newblock \url{https://arxiv.org/abs/1302.4488}, \href
{https://doi.org/10.1016/j.aim.2014.03.003}
{\path{doi:10.1016/j.aim.2014.03.003}}.
```

[Link 1](https://arxiv.org/abs/1302.4488) | [Link 2](https://doi.org/10.1016/j.aim.2014.03.003)

<a id="bib-latu-minimal-webs"></a>

### [LT26] `LaTu-minimal-webs`

```latex
G.~Latifi and D.~Tubbenhauer.
\newblock Minimal presentations of $\mathfrak{gl}_n$-web categories.
\newblock {\em J. Knot Theory Ramifications}, 35(12):2650028, 2026.
\newblock \url{https://arxiv.org/abs/2112.12688}, \href
{https://doi.org/10.1142/S0218216526500288}
{\path{doi:10.1142/S0218216526500288}}.
```

[Link 1](https://arxiv.org/abs/2112.12688) | [Link 2](https://doi.org/10.1142/S0218216526500288)

<a id="bib-li-generalized-ty"></a>

### [Lip10] `Li-generalized-TY`

```latex
J.~Liptrap.
\newblock Generalized {T}ambara--{Y}amagami categories.
\newblock 2010.
\newblock \url{https://arxiv.org/abs/1002.3166}, \href
{https://doi.org/10.48550/arXiv.1002.3166}
{\path{doi:10.48550/arXiv.1002.3166}}.
```

[Link 1](https://arxiv.org/abs/1002.3166) | [Link 2](https://doi.org/10.48550/arXiv.1002.3166)

<a id="bib-mopesn-categories-trivalent-vertex"></a>

### [MPS17] `MoPeSn-categories-trivalent-vertex`

```latex
S.~Morrison, E.~Peters, and N.~Snyder.
\newblock Categories generated by a trivalent vertex.
\newblock {\em Selecta Math. (N.S.)}, 23(2):817--868, 2017.
\newblock \url{https://arxiv.org/abs/1501.06869}, \href
{https://doi.org/10.1007/s00029-016-0240-3}
{\path{doi:10.1007/s00029-016-0240-3}}.
```

[Link 1](https://arxiv.org/abs/1501.06869) | [Link 2](https://doi.org/10.1007/s00029-016-0240-3)

<a id="bib-na-faithful-gradings"></a>

### [Nat13] `Na-faithful-gradings`

```latex
S.~Natale.
\newblock Faithful simple objects, orders and gradings of fusion categories.
\newblock {\em Algebr. Geom. Topol.}, 13(3):1489--1511, 2013.
\newblock \url{https://arxiv.org/abs/1110.1686}, \href
{https://doi.org/10.2140/agt.2013.13.1489}
{\path{doi:10.2140/agt.2013.13.1489}}.
```

[Link 1](https://arxiv.org/abs/1110.1686) | [Link 2](https://doi.org/10.2140/agt.2013.13.1489)

<a id="bib-no-semigroup-cohomology"></a>

### [Nov01] `No-semigroup-cohomology`

```latex
B.~V.~Novikov.
\newblock Semigroup cohomology and applications.
\newblock In K.~W.~Roggenkamp and M.~\c{S}tef\u{a}nescu, editors,
{\em Algebra---Representation Theory}, volume~28 of
{\em NATO Science Series II: Mathematics, Physics and Chemistry},
pages 219--234.
\newblock Kluwer Academic Publishers, Dordrecht, 2001.
\newblock \url{https://arxiv.org/abs/0803.0463}, \href
{https://doi.org/10.1007/978-94-010-0814-3_10}
{\path{doi:10.1007/978-94-010-0814-3_10}}.
```

[Link 1](https://arxiv.org/abs/0803.0463) | [Link 2](https://doi.org/10.1007/978-94-010-0814-3_10)

<a id="bib-os-rank-two"></a>

### [Ost03] `Os-rank-two`

```latex
V.~Ostrik.
\newblock Fusion categories of rank 2.
\newblock {\em Math. Res. Lett.}, 10(2--3):177--183, 2003.
\newblock \url{https://arxiv.org/abs/math/0203255},
\href{https://doi.org/10.4310/MRL.2003.v10.n2.a5}
{\path{doi:10.4310/MRL.2003.v10.n2.a5}}.
```

[Link 1](https://arxiv.org/abs/math/0203255) | [Link 2](https://doi.org/10.4310/MRL.2003.v10.n2.a5)

<a id="bib-plsasc-real-ty"></a>

### [PSS25] `PlSaSc-real-TY`

```latex
J.~Plavnik, S.~Sanford, and D.~Sconce.
\newblock {T}ambara--{Y}amagami categories over the reals: The nonsplit case.
\newblock {\em J. London Math. Soc.}, 112(6):e70355, 2025.
\newblock \url{https://arxiv.org/abs/2303.17843}, \href
{https://doi.org/10.1112/jlms.70355}
{\path{doi:10.1112/jlms.70355}}.
```

[Link 1](https://arxiv.org/abs/2303.17843) | [Link 2](https://doi.org/10.1112/jlms.70355)

<a id="bib-rotu-symmetric-webs"></a>

### [RT16] `RoTu-symmetric-webs`

```latex
D.~E.~V. Rose and D.~Tubbenhauer.
\newblock Symmetric webs, {J}ones--{W}enzl recursions, and $q$-{H}owe duality.
\newblock {\em Int. Math. Res. Not. IMRN}, 2016(17):5249--5290, 2016.
\newblock \href
{https://doi.org/10.1093/imrn/rnv302}
{\path{doi:10.1093/imrn/rnv302}}.
```

[Link 1](https://doi.org/10.1093/imrn/rnv302)

<a id="bib-rtw"></a>

### [RTW32] `RTW`

```latex
G.~Rumer, E.~Teller, and H.~Weyl.
\newblock Eine f\"ur die Valenztheorie geeignete Basis der bin\"aren
Vektorinvarianten.
\newblock {\em Nachr. Ges. Wiss. G\"ottingen, Math.-Phys. Kl.}, 499--504, 1932.
\newblock \url{https://eudml.org/doc/59396}.
```

[Link 1](https://eudml.org/doc/59396)

<a id="bib-se-nonsemisimple-near-group"></a>

### [Seb26] `Se-nonsemisimple-near-group`

```latex
D.~Sebbag.
\newblock On braided simple extensions and braided non-semisimple near-group categories.
\newblock {\em Comm. Algebra}, published online, 2026.
\newblock \url{https://arxiv.org/abs/2512.12556}, \href
{https://doi.org/10.1080/00927872.2026.2697293}
{\path{doi:10.1080/00927872.2026.2697293}}.
```

[Link 1](https://arxiv.org/abs/2512.12556) | [Link 2](https://doi.org/10.1080/00927872.2026.2697293)

<a id="bib-se-graphical-languages"></a>

### [Sel11] `Se-graphical-languages`

```latex
P.~Selinger.
\newblock A survey of graphical languages for monoidal categories.
\newblock In B.~Coecke, editor, {\em New Structures for Physics}, volume 813 of
{\em Lecture Notes in Physics}, pages 289--355. Springer, 2011.
\newblock \url{https://arxiv.org/abs/0908.3347}, \href
{https://doi.org/10.1007/978-3-642-12821-9_4}
{\path{doi:10.1007/978-3-642-12821-9_4}}.
```

[Link 1](https://arxiv.org/abs/0908.3347) | [Link 2](https://doi.org/10.1007/978-3-642-12821-9_4)

<a id="bib-shi-ty-indicators"></a>

### [Shi11] `Shi-TY-indicators`

```latex
K.~Shimizu.
\newblock {F}robenius--{S}chur indicators in {T}ambara--{Y}amagami categories.
\newblock {\em J. Algebra}, 332(1):543--564, 2011.
\newblock \url{https://arxiv.org/abs/1005.4500}, \href
{https://doi.org/10.1016/j.jalgebra.2011.02.002}
{\path{doi:10.1016/j.jalgebra.2011.02.002}}.
```

[Link 1](https://arxiv.org/abs/1005.4500) | [Link 2](https://doi.org/10.1016/j.jalgebra.2011.02.002)

<a id="bib-si-braided-near-group"></a>

### [Sie00] `Si-braided-near-group`

```latex
J.~Siehler.
\newblock Braided near-group categories.
\newblock 2000.
\newblock \url{https://arxiv.org/abs/math/0011037}, \href
{https://doi.org/10.48550/arXiv.math/0011037}
{\path{doi:10.48550/arXiv.math/0011037}}.
```

[Link 1](https://arxiv.org/abs/math/0011037) | [Link 2](https://doi.org/10.48550/arXiv.math/0011037)

<a id="bib-si-near-group"></a>

### [Sie03] `Si-near-group`

```latex
J.~Siehler.
\newblock Near-group categories.
\newblock {\em Algebr. Geom. Topol.}, 3:719--775, 2003.
\newblock \url{https://arxiv.org/abs/math/0209073}, \href
{https://doi.org/10.2140/agt.2003.3.719}
{\path{doi:10.2140/agt.2003.3.719}}.
```

[Link 1](https://arxiv.org/abs/math/0209073) | [Link 2](https://doi.org/10.2140/agt.2003.3.719)

<a id="bib-st-adjunction"></a>

### [Str24] `St-adjunction`

```latex
M.~Stroiński.
\newblock Identity in the presence of adjunction.
\newblock {\em Int. Math. Res. Not. IMRN}, 2024(18):12711--12745, 2024.
\newblock \url{https://arxiv.org/abs/2401.09892},
\href{https://doi.org/10.1093/imrn/rnae166}
{\path{doi:10.1093/imrn/rnae166}}.
```

[Link 1](https://arxiv.org/abs/2401.09892) | [Link 2](https://doi.org/10.1093/imrn/rnae166)

<a id="bib-suchzh-rank-two"></a>

### [SCZ25] `SuChZh-rank-two`

```latex
H.~Sun, H.-X.~Chen, and Y.~Zhang.
\newblock Notes on semisimple monoidal categories of rank two.
\newblock {\em Algebr. Represent. Theory}, 28(4):1055--1071, 2025.
\newblock \url{https://arxiv.org/abs/2312.06943},
\href{https://doi.org/10.1007/s10468-025-10351-8}
{\path{doi:10.1007/s10468-025-10351-8}}.
```

[Link 1](https://arxiv.org/abs/2312.06943) | [Link 2](https://doi.org/10.1007/s10468-025-10351-8)

<a id="bib-sz-skew-bialgebroids"></a>

### [Szl12] `Sz-skew-bialgebroids`

```latex
K.~Szlach\'anyi.
\newblock Skew-monoidal categories and bialgebroids.
\newblock {\em Adv. Math.}, 231(3--4):1694--1730, 2012.
\newblock \url{https://arxiv.org/abs/1201.4981}, \href
{https://doi.org/10.1016/j.aim.2012.06.027}
{\path{doi:10.1016/j.aim.2012.06.027}}.
```

[Link 1](https://arxiv.org/abs/1201.4981) | [Link 2](https://doi.org/10.1016/j.aim.2012.06.027)

<a id="bib-taya-fusion-rules"></a>

### [TY98] `TaYa-fusion-rules`

```latex
D.~Tambara and S.~Yamagami.
\newblock Tensor categories with fusion rules of self-duality for finite abelian groups.
\newblock {\em J. Algebra}, 209(2):692--707, 1998.
\newblock \href
{https://doi.org/10.1006/jabr.1998.7558}
{\path{doi:10.1006/jabr.1998.7558}}.
```

[Link 1](https://doi.org/10.1006/jabr.1998.7558)

<a id="bib-th-braided-near-group"></a>

### [Tho11] `Th-braided-near-group`

```latex
J.~Thornton.
\newblock On braided near-group categories.
\newblock 2011.
\newblock \url{https://arxiv.org/abs/1102.4640}, \href
{https://doi.org/10.48550/arXiv.1102.4640}
{\path{doi:10.48550/arXiv.1102.4640}}.
```

[Link 1](https://arxiv.org/abs/1102.4640) | [Link 2](https://doi.org/10.48550/arXiv.1102.4640)

<a id="bib-tu-qt"></a>

### [Tub25] `Tu-qt`

```latex
D.~Tubbenhauer.
\newblock Quantum topology without topology.
\newblock 2025.
\newblock \url{https://arxiv.org/abs/2506.18918}, \href
{https://doi.org/10.48550/arXiv.2506.18918}
{\path{doi:10.48550/arXiv.2506.18918}}.
```

[Link 1](https://arxiv.org/abs/2506.18918) | [Link 2](https://doi.org/10.48550/arXiv.2506.18918)

<a id="bib-tu-sandwich-cellular"></a>

### [Tub24] `Tu-sandwich-cellular`

```latex
D.~Tubbenhauer.
\newblock Sandwich cellularity and a version of cell theory.
\newblock {\em Rocky Mountain J. Math.}, 54(6):1733--1773, 2024.
\newblock \url{https://arxiv.org/abs/2206.06678}, \href
{https://doi.org/10.1216/rmj.2024.54.1733}
{\path{doi:10.1216/rmj.2024.54.1733}}.
```

[Link 1](https://arxiv.org/abs/2206.06678) | [Link 2](https://doi.org/10.1216/rmj.2024.54.1733)

<a id="bib-tuvi-monoidal-tqft"></a>

### [TV17] `TuVi-monoidal-tqft`

```latex
V.G.~Turaev and A.~Virelizier.
\newblock {\em Monoidal categories and topological field theory}, volume 322 of
{\em Progress in Mathematics}.
\newblock Birkh{\"a}user/Springer, Cham, 2017.
\newblock \href {https://doi.org/10.1007/978-3-319-49834-8}
{\path{doi:10.1007/978-3-319-49834-8}}.
```

[Link 1](https://doi.org/10.1007/978-3-319-49834-8)

<a id="bib-wa-topological"></a>

### [Wan10] `Wa-topological`

```latex
Z.~Wang.
\newblock {\em Topological quantum computation}.
\newblock CBMS Regional Conference Series in Mathematics, 112.
\newblock American Mathematical Society, Providence, RI, 2010.
\newblock \href
{https://doi.org/10.1090/cbms/112}
{\path{doi:10.1090/cbms/112}}.
```

[Link 1](https://doi.org/10.1090/cbms/112)

<a id="bib-ya-invariant-graphs"></a>

### [Yam89] `Ya-invariant-graphs`

```latex
S.~Yamada.
\newblock An invariant of spatial graphs.
\newblock {\em J. Graph Theory}, 13(5):537--551, 1989.
\newblock \href {https://doi.org/10.1002/jgt.3190130503}
{\path{doi:10.1002/jgt.3190130503}}.
```

[Link 1](https://doi.org/10.1002/jgt.3190130503)

<a id="bib-ya-polygonal"></a>

### [Yam02] `Ya-polygonal`

```latex
S.~Yamagami.
\newblock Polygonal presentations of semisimple tensor categories.
\newblock {\em J. Math. Soc. Japan}, 54(1):61--88, 2002.
\newblock \href
{https://doi.org/10.2969/jmsj/1191593955}
{\path{doi:10.2969/jmsj/1191593955}}.
```

[Link 1](https://doi.org/10.2969/jmsj/1191593955)
