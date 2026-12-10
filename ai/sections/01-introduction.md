# 1. Introduction

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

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

 Every product of two simples is multiplicity-free, but $m^{\otimes3}$ contains $|A|$ copies of $m$. Fusing (meaning multiplication) the first two copies of $m$ first labels these copies by the intermediate summand $a\in A$; fusing the last two first gives another such basis. The associator is the change-of-basis matrix between them. Tambara and Yamagami classified these categories over $\mathbb C$ [[TY98](../paper.md#bib-taya-fusion-rules)]. The group must be abelian, and the associators are determined by a symmetric nondegenerate bicharacter and a scalar whose square is the reciprocal of the group order. In the bases above, the associator on $m^{\otimes3}$ is, up to this scalar, the character table of $A$, hence a finite Fourier matrix.

Their simplicity makes TY categories a useful testing ground for other structures on tensor categories. Braidings were classified in [[Sie00](../paper.md#bib-si-braided-near-group)], and Frobenius--Schur indicators were computed in [[Shi11](../paper.md#bib-shi-ty-indicators)]. TY categories also sit inside the larger class of near-group categories, where the square of the noninvertible simple may contain copies of that simple [[EG14](../paper.md#bib-evga-near-group-doubles), [Sie03](../paper.md#bib-si-near-group)]; see also [[Tho11](../paper.md#bib-th-braided-near-group)] for braidings. Generalized TY categories allow several noninvertible simples, whose pairwise products still decompose into invertible simples [[Lip10](../paper.md#bib-li-generalized-ty), [Nat13](../paper.md#bib-na-faithful-gradings)].

These generalizations keep a group of invertible simple objects and change the noninvertible part of the category. Our question goes in a different direction. We keep one additional simple object, but weaken the algebraic structure carried by the other simples: a semigroup replaces the group, so these objects need no longer be invertible.

<a id="ai-statement-001"></a>


**Remark 1A.2.** [Source](../source.tex#L922); [PDF p. 2](../source.pdf#page=2).


Before going further, let us fix some language. We use the terminology of [[EGNO15](../paper.md#bib-etgenios-tensor-categories)] and string diagrams throughout, and assume some familiarity with both. (For accounts emphasizing the diagrammatic point of view, see e.g. [[Tub25](../paper.md#bib-tu-qt), [TV17](../paper.md#bib-tuvi-monoidal-tqft)].) Roughly, tensor product places diagrams side by side, composition stacks them, and decompositions into simple summands are recorded by trivalent vertices; see, e.g., [[JS91](../paper.md#bib-jost-tensor-calculus), [Sel11](../paper.md#bib-se-graphical-languages)]. Different fusion trees give different bases, and associators give the corresponding changes of basis. This change of fusion tree is called recoupling.

As the reader might have noticed at this point, we often use terminology from the physics literature, for example fusion, channels, and recoupling; see, e.g., [[Wan10](../paper.md#bib-wa-topological)].

Diagrammatic generators-and-relations presentations have a long history, going back at least to the 1930s [[Bra37](../paper.md#bib-br), [RTW32](../paper.md#bib-rtw)]. More closely related to the present paper are the later theories of spiders and webs, e.g., [[Kup96](../paper.md#bib-ku-spiders), [MPS17](../paper.md#bib-mopesn-categories-trivalent-vertex), [Yam89](../paper.md#bib-ya-invariant-graphs)] and general constructions in semisimple tensor categories as, e.g., in [[Bar16](../paper.md#bib-ba-fusion-diagrams), [Yam02](../paper.md#bib-ya-polygonal)]. (For the reader familiar with some of these, none of the pictures below will look surprising.) We also borrow some of the exposition from [[DT24](../paper.md#bib-detu-dicyclic), [LT26](../paper.md#bib-latu-minimal-webs), [RT16](../paper.md#bib-rotu-symmetric-webs)].

Of course, and that is part of the point, the categories we consider are semisimple and very easy. So it is no surprise that several related, and even closely related, constructions (diagrammatic or "essentially diagrammatic") are known, maybe too many to cite here.

Our diagrammatic language is the following. We use black strands for the (semi)group part and a heavier red strand for the additional object $m$: 

```latex
\text{[D001]}
,
\qquad
a\in A.
```

 [D001](../diagram-index.md#d001)

 We refer to these as the black and red calculus. The fusion rules, associators, rigidity, braidings etc. are encoded in pictures of the form (here $\omega,d$ and $\chi$ are certain scalars) 

```latex
\text{[D002]},\text{[D003]},
 \text{[D004]}
 =\omega(r,s,t)^{-1}\text{[D005]},
 \text{[D006]}=d_m,
 \text{[D007]}=\chi(a,a)\text{[D008]}\,\text{[D009]},
```

 [D002](../diagram-index.md#d002); [D003](../diagram-index.md#d003); [D004](../diagram-index.md#d004); [D005](../diagram-index.md#d005); [D006](../diagram-index.md#d006); [D007](../diagram-index.md#d007); [D008](../diagram-index.md#d008); [D009](../diagram-index.md#d009)

 and we get a calculus of (colored) trees, potentially with extra structure.

<a id="ai-statement-002"></a>


**Remark 1A.3.** [Source](../source.tex#L968); [PDF p. 2](../source.pdf#page=2).


The paper can be read without color: in black and white, the red strand is distinguished by being thicker and lightly shaded.


<a id="section-1b"></a>

### 1B. Why semigroups?

<!-- Source: source.tex line 972; PDF page 2. -->


There is a simple reason to try semigroups: one gets new behavior. Already the idempotent monoid $E_2=\{1,e\}$ with $e^2=e$ shows genuinely new features. The nonunit $e$ has no dual, but it can still cross, and there is also a red extension with $em=me=m,m^2=e$. Both give generally new pictures: 

```latex
\text{[D010]}=\text{[D011]},\quad
 \text{[D012]}\,\text{[D013]}=\text{[D014]}.
```

 [D010](../diagram-index.md#d010); [D011](../diagram-index.md#d011); [D012](../diagram-index.md#d012); [D013](../diagram-index.md#d013); [D014](../diagram-index.md#d014)

 For example, having a middle edge labeled $e$ makes the red object behave locally like a TY object, but its cup and cap use the local unit $e$, not the global unit $1$. The ambient category is therefore not rigid.

This is useful rather than pathological. Nonrigid semisimple monoidal categories are much less constrained than fusion categories (already in rank two, compare [[Ost03](../paper.md#bib-os-rank-two)] with [[SCZ25](../paper.md#bib-suchzh-rank-two)]; see also e.g. [[CZ20](../paper.md#bib-chzh-reconstruction)] and, for recent rigidity results, [[EP26](../paper.md#bib-etpe-rigidity)]). The examples here are small enough that one can still calculate explicitly which parts of the TY calculus survive without rigidity.


<a id="section-1c"></a>

### 1C. This paper's contribution

<!-- Source: source.tex line 992; PDF page 3. -->


The black calculus itself works for every finite semigroup: multiplication trees describe semigroup-graded vector spaces, and associativity remains invertible. The real question is what happens after adding the extra TY object.

There is an immediate obstruction to keeping the literal TY rules. As we will see (cf. [Theorem 3B.2](../paper.md#thm-semigroup-obstruction)), the formulas $sm=ms=m$ and $m^2=\bigoplus_{x\in S}x$ force $S$ to be a group. If instead one insists on the literal TY rule, this failure is already visible for the idempotent monoid from $(e\otimes m)\otimes m\cong1\oplus e$, whereas $e\otimes(m\otimes m)\cong e\oplus e$.

Our main solution is to keep invertible associators but restrict the channels occurring in $m^2$. Their support is forced to be a two-sided ideal which is itself a group (a group ideal), with constant multiplicity; see [Lemma 3C.4](../paper.md#lem-stationary-channels). We treat multiplicity one. If $A\subset S$ is such an ideal, with identity $e$, then $\phi(s)=se=es$ defines a retraction $\phi:S\to A$. When $A$ is abelian and carries TY data, the usual TY coefficients extend to the ambient semigroup by evaluating black labels through $\phi$, while the original semigroup labels remain on the boundary.

<a id="ai-statement-003"></a>


**Remark 1C.1.** [Source](../source.tex#L1015); [PDF p. 3](../source.pdf#page=3).


Another feature of the semigroup setting is that notions standard in semigroup theory, such as group ideals (see, for example, [[CP61](../paper.md#bib-clpr-semigroups), [Gre51](../paper.md#bib-gr-structure-semigroups)]), appear naturally in the categorical structure. Such phenomena do not arise in the usual group-based theory of tensor categories.

We give a generators-and-relations presentation of the resulting category and give bases of all morphism spaces; see [Theorem 5D.3](../paper.md#thm-presentation). Positive tensor powers of $m$ remain entirely inside the local TY subcategory, so their endomorphism algebras are the ordinary TY algebras, realized directly by the channel calculus.

The ambient category nevertheless behaves differently. Cups and caps for $m$ use the local unit $e$, so they need not define ambient duals. Crossings can extend further: we determine exactly when the local TY braiding extends to the full semigroup category.

<a id="ai-statement-004"></a>


**Remark 1C.2.** [Source](../source.tex#L1035); [PDF p. 3](../source.pdf#page=3).


There is a second way around the obstruction: keep all red-red channels but allow reassociation to be noninvertible. This leads towards skew monoidal structures [[LS14](../paper.md#bib-last-skew-monoidal), [Szl12](../paper.md#bib-sz-skew-bialgebroids)]. We give one explicit example for the idempotent monoid $E_2$, but do not pursue this direction further.

All calculations are over an algebraically closed field of arbitrary characteristic. The local TY classification in this generality is already contained in [[Lip10](../paper.md#bib-li-generalized-ty), Example 4.6 and Corollary 4.10]; our purpose is to derive it diagrammatically and for the semigroup extension. (Over a nonclosed field, simple objects need not be split. This is a different question; for TY categories over the reals, see e.g. [[PSS25](../paper.md#bib-plsasc-real-ty)].)

<a id="ai-statement-005"></a>


**Remark 1C.3.** [Source](../source.tex#L1050); [PDF p. 3](../source.pdf#page=3).


Interestingly, the only field restriction is that $|A|$ be nonzero in the ground field; there is no corresponding restriction on $|S|$.

This gives behavior absent over $\mathbb C$. For example, in characteristic two a TY category for an odd-order group is still semisimple and rigid, but has zero global dimension and is therefore not separable; compare [[Eti18](../paper.md#bib-et-faithful-lifting), [ENO05](../paper.md#bib-etnios-fusion)]. We also show that passing to finite tensor categories does not rescue the literal TY Grothendieck rules in the excluded characteristics; see [Proposition 4E.14](../paper.md#prop-ty-splitting). This contrasts with genuinely nonsemisimple near-group categories as e.g. in [[EO04](../paper.md#bib-etos-finite-tensor), [Seb26](../paper.md#bib-se-nonsemisimple-near-group)].

For the accompanying Lean formalization, see [Section 1E](../paper.md#sec-lean).


<a id="section-1d"></a>

### 1D. Some interesting new categories

<!-- Source: source.tex line 1068; PDF page 3. -->


There are many interesting non-group choices of $A\subset S$ one could try. One may adjoin a new global unit to an abelian group $A$; take $A$ to be the periodic group ideal of a finite cyclic monoid; take $S=A\times T$ for any finite semigroup $T$ with zero; or use a two-level construction $S=H\sqcup A$, with the action of $H$ on $A$ induced by a homomorphism $H\to A$. More generally, one can inflate the elements of $A$ by adding several ambient labels with the same image under $\phi$.

Diagram monoids give particularly concrete candidates (see e.g. [[CT26](../paper.md#bib-cotu-mobius), [HR05](../paper.md#bib-hara-partition-algebras), [HT25](../paper.md#bib-hetu-affine-diagram), [KST24](../paper.md#bib-khovanov-monoidal-2024)] for such monoids). In rook and Brauer monoids one can choose $A$ inside a maximal subgroup at a fixed idempotent and enlarge it by suitable ambient diagrams. The same idea can be tried for annular and affine diagram monoids, and for the Möbius strip diagram monoids, where the additional nonorientable decorations provide further ambient labels. In such examples the map $\phi:S\to A$ often has a direct diagrammatic interpretation by forgetting, deleting, or closing the parts of the diagram outside the chosen local sector. For this construction, the chosen ambient diagrams must form a finite subsemigroup in which the chosen abelian subgroup is a two-sided ideal. Being a maximal subgroup at an idempotent does not by itself ensure this.

These examples suggest that the construction is far from being restricted to ad hoc semigroups (such as adjoining a global unit to $A$). For brevity, we do not discuss these examples further.


<a id="section-1e"></a>

### 1E. Computations and Lean verification

<!-- Source: source.tex line 1092; PDF page 4. -->


<a id="sec-lean"></a>


The companion repository [[CaT26](../paper.md#bib-caotu-ty-code)] contains Lean 4 proofs of the 76 numbered lemmas, propositions and theorems in Sections [2](../paper.md#sec-pointed)--[8](../paper.md#sec-braiding). Its theorem index lists the Lean declarations for each result.


<a id="rem-lean-scope"></a>


**Remark 1E.1.** [Source](../source.tex#L1099); [PDF p. 4](../source.pdf#page=4).


For [Theorem 4E.10](../paper.md#thm-cl-classification), `recognizeFusionRulesWithInverse` starts from the fusion isomorphisms and constructs a monoidal equivalence with the diagram category. For [Theorem 5D.3](../paper.md#thm-presentation), `fixedTreeBasis_apply` identifies the basis vectors of each diagram Hom-space on nonempty words with the corresponding pairs of fusion trees.

The formalization also keeps track of which unit a diagram uses. For a proper group ideal with identity $e$, closing a red strand locally gives an endomorphism of $e$. For [Proposition 7E.7](../paper.md#prop-cup-rotation), `secondIndicatorOperator_eq` identifies the degree-two indicator operator with pivotal rotation on the local two-output space. For [Proposition 8F.1](../paper.md#prop-torus), `trefoil_diagram` evaluates the three-crossing closure with its framing correction. The identification of the closed braid with the trefoil is the usual topological one.

**Acknowledgments.** This paper is part of the first author's PhD thesis. SC was supported by the Postgraduate Research Scholarship based on the ARC Future Fellowship FT230100489, and DT by the ARC Future Fellowship FT230100489. It remains an open question for DT whether it's a good or bad sign that zero lines of TikZ code were written by hand for this paper.

**AI declaration.** During the preparation of this manuscript, the authors used ChatGPT, Codex, Claude, and Gemini (several mid-2026 models). Interactive drafting was employed for two specific components: mathematical statements were refined through back-and-forth prompts, and TikZ figures were generated by converting the authors' textual descriptions and hand-drawn concepts into LaTeX code. Additionally, the models were used for standard language editing, literature verification, and exploratory discussions. The core ideas and research questions are solely due to the authors, who hold full responsibility for the manuscript's conclusions.


