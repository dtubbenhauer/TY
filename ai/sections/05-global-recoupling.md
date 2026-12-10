# 5. Global recoupling

Part of *The Tambara–Yamagami calculus and finite semigroups*, snapshot 2026-12-10. [Reading guide](../../AI_README.md) · [complete text](../paper.md). Mathematical displays retain literal LaTeX; drawing markers link to exact source.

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


**Definition 5A.1.** [Source](../source.tex#L3236); [PDF p. 26](../source.pdf#page=26).


The *TY extension associated to* $(S,A,\chi,\tau)$ is the semisimple $k$-linear category $\mathcal C_S$ with simple labels $S\sqcup\{m\}$, fusion rules [Equation 3C.6](../paper.md#eq-group-ideal-rules), and the following associators.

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

 [D144](../diagram-index.md#d144); [D145](../diagram-index.md#d145); [D146](../diagram-index.md#d146); [D147](../diagram-index.md#d147); [D148](../diagram-index.md#d148); [D149](../diagram-index.md#d149); [D150](../diagram-index.md#d150); [D151](../diagram-index.md#d151); [D152](../diagram-index.md#d152); [D153](../diagram-index.md#d153); [D154](../diagram-index.md#d154); [D155](../diagram-index.md#d155); [D156](../diagram-index.md#d156); [D157](../diagram-index.md#d157); [D158](../diagram-index.md#d158); [D159](../diagram-index.md#d159)

 Here inverses are taken in $A$. If $S$ is a monoid, then $\phi(1)=e$ and associators involving the global unit are identities.

From now on we say msemigroupal to mean semigroupal on the semigroup input together with the fusion rules for $m$ in [Proposition 3C.5](../paper.md#prop-group-ideal-extension).


<a id="prop-ambient-recoupling"></a>


**Proposition 5A.2.** (Transfer of recoupling) [Source](../source.tex#L3286); [PDF p. 27](../source.pdf#page=27).


These formulas define the category $\mathcal C_S$ of [Proposition 3C.5](../paper.md#prop-group-ideal-extension). They give a faithful functor preserving tensor products up to the natural identifications, that is, a msemigroupal functor 

```latex
F_\phi:\mathcal C_S\longrightarrow\mathcal C_A,\qquad s\longmapsto\phi(s),\quad m\longmapsto m,
```

 monoidal when $S$ is a monoid, whose restriction to $\mathcal C_A$ is the identity.

**Proof.**

The functor keeps scalar matrix entries and direct sum copy indices, so it is faithful even when distinct labels have the same image. The identities $\phi(st)=\phi(s)\phi(t)$, $sx=\phi(s)x$ and $xs=x\phi(s)$ for $x\in A$ identify the products and admissible channels. Applying $F_\phi$ turns both routes of every mixed pentagon into the corresponding TY routes. All-black components are identities. Faithfulness therefore proves equality of the two routes in $\mathcal C_S$. For a monoid, $\phi(1)=e$ also gives compatibility with the unit.

*End of proof.*

Distinct black labels can have the same image, so the functor need not be full. The inclusion $\mathcal C_A\subset\mathcal C_S$ is full and semigroupal; it preserves the global unit exactly when $S=A$.


<a id="ex-proper-group-ideal"></a>


**Example 5A.3.** (A nontrivial proper group ideal) [Source](../source.tex#L3313); [PDF p. 27](../source.pdf#page=27).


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

 [D160](../diagram-index.md#d160); [D161](../diagram-index.md#d161); [D162](../diagram-index.md#d162); [D163](../diagram-index.md#d163); [D164](../diagram-index.md#d164); [D165](../diagram-index.md#d165)

 Thus the recoupling coefficients and internal channels only see $\phi(s)=a$, while the boundary still remembers $s$.

The ambient category $\mathcal C_S$ has four black simple objects, twice as many as the local TY category $\mathcal C_A$, but it is no longer rigid: the global unit is $1$, whereas $m^2=e\oplus a$ contains only the local unit $e$. Thus $m$ has no ambient dual.


<a id="cor-ambient-field"></a>


**Proposition 5A.4.** (Field condition for the extension) [Source](../source.tex#L3345); [PDF p. 28](../source.pdf#page=28).


A finite semigroup with abelian group ideal $A$ supports the above construction precisely when $|A|\ne0$ in $k$. Its parameter satisfies $|A|\tau^2=1$; no invertibility condition on $|S|$ is imposed.

**Proof.**

For $|A|>1$, apply [Theorem 4E.10](../paper.md#thm-cl-classification) and [Proposition 5A.2](../paper.md#prop-ambient-recoupling). For $A=\{e\}$ use $\chi=1$ and $\tau^2=1$.

*End of proof.*

The associators determine relations between trees with the same boundary word. Together with cancellation at a vertex, these relations present $\mathcal C_S$, just as multiplication trees present $\operatorname{Vec}_S$.


<a id="section-5b"></a>

### 5B. Generators and relations

<!-- Source: source.tex line 3361; PDF page 28. -->


Fix $(S,A,\phi,\chi,\tau)$ as above and put $\mathcal L=S\sqcup\{m\}$. We use the normal basis of [Section 5A](../paper.md#sec-normal-associators), with $\omega=1$ on black triples. This choice of vertex bases and the strictness of the diagram category are separate conventions. The possible outputs are 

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

 [D166](../diagram-index.md#d166); [D167](../diagram-index.md#d167); [D168](../diagram-index.md#d168); [D169](../diagram-index.md#d169); [D170](../diagram-index.md#d170); [D171](../diagram-index.md#d171); [D172](../diagram-index.md#d172); [D173](../diagram-index.md#d173)

 Write $p_{mm}^{a}=p_a$ and $i_{mm}^{a}=i_a$. For a monoid erase only its global unit $1$ and impose $p_{1r}^r=i_{1r}^r=p_{r1}^r=i_{r1}^r=\operatorname{id}_r$. If $e\ne1$, retain the local-unit vertices and edges: 

```latex
i_e=\text{[D174]}:e\longrightarrow mm,\qquad
 p_e=\text{[D175]}:mm\longrightarrow e.
```

 [D174](../diagram-index.md#d174); [D175](../diagram-index.md#d175)

 For $a\in A$, put $e_a=i_ap_a$.

The vertex relations [Equation 4A.3](../paper.md#eq-resolution) are drawn as 

```latex
\begin{equation*}
\text{[D176]}=\delta_{t,u}\,\text{[D177]},\qquad
 \sum_{t\in\operatorname{Out}(r,s)}\text{[D178]}=\text{[D179]}\,\text{[D180]}.
\end{equation*}
```

 [D176](../diagram-index.md#d176); [D177](../diagram-index.md#d177); [D178](../diagram-index.md#d178); [D179](../diagram-index.md#d179); [D180](../diagram-index.md#d180)


The empty diagram represents $\operatorname{id}_1$ in the monoid case. Progressive isotopy preserves the ordered input and output sides, e.g.:


```latex
\begin{equation*}
\text{[D181]}=\text{[D182]},\qquad
 \text{[D183]}=\text{[D184]}.
\end{equation*}
```

 [D181](../diagram-index.md#d181); [D182](../diagram-index.md#d182); [D183](../diagram-index.md#d183); [D184](../diagram-index.md#d184)

 The interchange law of [Remark 2C.5](../paper.md#remark-isotopy) applies to these vertices and to whole subdiagrams. No bends are included among these generators.

Moreover, the associators in [Section 5A](../paper.md#sec-normal-associators) act on splitting trees. The fusion form [Equation 4A.6](../paper.md#eq-two-tree-moves) uses $F^{-1}$ and gives the defining tree relations. For $s,t,u\in S$ and $a,b,x\in A$, the relations are:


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

 [D185](../diagram-index.md#d185); [D186](../diagram-index.md#d186); [D187](../diagram-index.md#d187); [D188](../diagram-index.md#d188); [D189](../diagram-index.md#d189); [D190](../diagram-index.md#d190); [D191](../diagram-index.md#d191); [D192](../diagram-index.md#d192)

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

 [D193](../diagram-index.md#d193); [D194](../diagram-index.md#d194); [D195](../diagram-index.md#d195); [D196](../diagram-index.md#d196); [D197](../diagram-index.md#d197); [D198](../diagram-index.md#d198)

 With three red inputs, the fusion coefficients are the entries of $F^{-1}$:


<a id="eq-r-mmm"></a>


```latex
\begin{equation}
\text{[D199]}
 =\sum_{b\in A}\tau\chi(a,b)\text{[D200]}.
\end{equation}
```

 [D199](../diagram-index.md#d199); [D200](../diagram-index.md#d200)


<a id="def-d"></a>
<a id="def-vertex"></a>


**Definition 5B.6.** [Source](../source.tex#L3443); [PDF p. 29](../source.pdf#page=29).


The diagram category $\mathcal D(S;A,\chi,\tau)$ is the $k$-linear strict msemigroupal category generated by [Equation 5B.1](../paper.md#eq-generators), modulo [Equation 4A.3](../paper.md#eq-resolution) and [Equation 5B.2](../paper.md#eq-r-aaa)--[Equation 5B.5](../paper.md#eq-r-mmm). For nonunital $S$ its objects are nonempty words in $\mathcal L$. For a monoid it is strict monoidal, with objects the words in $(S\setminus\{1\})\sqcup\{m\}$ including the empty word, and the global-unit convention above. Diagrams are taken up to progressive planar isotopy, preserving every vertex's ordered input and output sides. As before, $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ adjoins finite direct sums and matrices of morphisms.

For $S=A$ the category $\mathcal D(S;A,\chi,\tau)$ is the TY diagram category $\mathcal D(A,\chi,\tau)$.


<a id="lem-splitting-relations"></a>


**Lemma 5B.7.** (Splitting relations) [Source](../source.tex#L3458); [PDF p. 29](../source.pdf#page=29).


The relations of $\mathcal D(S;A,\chi,\tau)$ imply the splitting equations [Equation 4A.6](../paper.md#eq-two-tree-moves), obtained by strictifying the associator formulas.

**Proof.**

Multiply the fusion relation by the matrix $F$ to obtain $P_f^R=\sum_e F_{f,e}P_e^L$. Contract with $I_g^L$ and use [Equation 4A.3](../paper.md#eq-resolution) at its two vertices: 

```latex
P_f^RI_g^L=\sum_eF_{f,e}P_e^LI_g^L=F_{f,g}\operatorname{id}_u.
```

 Applying the resolution twice also gives $\operatorname{id}_{rst}=\sum_{u,f}I_f^RP_f^R$. Hence $I_g^L=\sum_fF_{f,g}I_f^R$, as required.

*End of proof.*


<a id="lem-evaluation"></a>


**Lemma 5B.8.** (Evaluation) [Source](../source.tex#L3475); [PDF p. 29](../source.pdf#page=29).


Sending a word to its left-associated tensor product in $\mathcal C_S$ and vertices to the normal projections and inclusions defines a functor $\mathcal E:\mathcal D(S;A,\chi,\tau)\to\mathcal C_S$. Its tensor maps are the natural reassociations, so it is strong semigroupal, and monoidal when $S$ is a monoid.

**Proof.**

The projections and inclusions in $\mathcal C_S$ satisfy [Equation 4A.3](../paper.md#eq-resolution). By $F=P_R\alpha I_L$, comparing fusion trees uses $F^{-1}$ and gives exactly [Equation 5B.2](../paper.md#eq-r-aaa)--[Equation 5B.5](../paper.md#eq-r-mmm). The pentagon proved in [Proposition 5A.2](../paper.md#prop-ambient-recoupling) makes these comparisons compatible with tensor product.

Equivalently, first evaluate in the word strictification of $\mathcal C_S$, where the diagram relations hold as equalities. The functor back to $\mathcal C_S$ sends each word to its left-associated product and has the stated reassociations as tensor maps. For a monoid these also respect the unit maps.

*End of proof.*


<a id="ex-order-two-red-relations"></a>


**Example 5B.9.** (The two order-two monoids) [Source](../source.tex#L3497); [PDF p. 30](../source.pdf#page=30).


For $A=G_2=\{1,g\}$ with $g^2=1$, nondegeneracy gives $\chi(g,g)=-1$ and $\tau=\nu/\sqrt2$, $\nu=\pm1$ over $\mathbb C$. The two red channels resolve the identity, 

```latex
\text{[D201]}\,\text{[D202]}
 =\text{[D203]}+\text{[D204]},
```

 [D201](../diagram-index.md#d201); [D202](../diagram-index.md#d202); [D203](../diagram-index.md#d203); [D204](../diagram-index.md#d204)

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

 [D205](../diagram-index.md#d205); [D206](../diagram-index.md#d206); [D207](../diagram-index.md#d207); [D208](../diagram-index.md#d208); [D209](../diagram-index.md#d209); [D210](../diagram-index.md#d210)

 Here $F=F^{-1}$, so the fusion relations have the same coefficients as [Equation 5B.10](../paper.md#eq-z2-f-rows). For example, 

```latex
\begin{equation*}
\text{[D211]}
 =\frac{\nu}{\sqrt2}\left(
 \text{[D212]}-\text{[D213]}\right).
\end{equation*}
```

 [D211](../diagram-index.md#d211); [D212](../diagram-index.md#d212); [D213](../diagram-index.md#d213)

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

 [D214](../diagram-index.md#d214); [D215](../diagram-index.md#d215); [D216](../diagram-index.md#d216); [D217](../diagram-index.md#d217); [D218](../diagram-index.md#d218); [D219](../diagram-index.md#d219)


For the idempotent monoid $E_2=\{1,e\}$, $e^2=e$, the group ideal is $A=\{e\}$. The restricted rule has only one red channel: 

```latex
\text{[D220]}\,\text{[D221]}=\text{[D222]}.
```

 [D220](../diagram-index.md#d220); [D221](../diagram-index.md#d221); [D222](../diagram-index.md#d222)

 Writing $\tau^2=1$ for its three-red coefficient, the only nontrivial recoupling is 

```latex
\begin{equation*}
\text{[D223]}
 =\tau\,\text{[D224]}.
\end{equation*}
```

 [D223](../diagram-index.md#d223); [D224](../diagram-index.md#d224)

 Notice that here the three simple objects themselves form the monoid 

```latex
M_3=\{1,e,m\},\qquad e^2=e,\quad em=me=m,\quad m^2=e.
```

 Thus this example is exactly a monoid-graded category $\operatorname{Vec}_{{M_3}}^\omega$ of [Section 2](../paper.md#sec-pointed), and its monoidal structures are classified by $H^3(M_3,k^\times)$.


<a id="section-5c"></a>

### 5C. Fusion trees

<!-- Source: source.tex line 3552; PDF page 30. -->


<a id="sec-basis"></a>


A tree successively resolves a word into simple summands. Unlike the all-black case, its internal channels need not be unique.

<a id="ai-statement-076"></a>


**Definition 5C.1.** (Fusion trees) [Source](../source.tex#L3557); [PDF p. 30](../source.pdf#page=30).


Fix a planar binary tree $T$ with ordered leaves $w=s_1\cdots s_n$. A labelling is *admissible* if the output at every vertex belongs to $\operatorname{Out}(r,s)$ for its two inputs. Denote by $\Lambda_T(w;t)$ the labellings with root $t$. Composing projections gives $P^T_\lambda:w\to t$; composing inclusions in the reverse order gives $I^T_\lambda:t\to w$. A one-leaf tree is a strand; a monoid also has the empty tree, with root $1$ and map $\operatorname{id}_1$.


<a id="lem-trees"></a>


**Lemma 5C.2.** [Source](../source.tex#L3567); [PDF p. 30](../source.pdf#page=30).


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

 [D225](../diagram-index.md#d225); [D226](../diagram-index.md#d226)

 If a label fails to match, the diagram is zero; otherwise only the root strand remains. For the second identity, we reverse the induction using 

```latex
\text{[D227]}\,\text{[D228]}=\sum_{t\in\operatorname{Out}(r,s)}\text{[D229]}.
```

 [D227](../diagram-index.md#d227); [D228](../diagram-index.md#d228); [D229](../diagram-index.md#d229)

 Sum at the root and then in each subtree. Strands and empty trees need no replacement.

*End of proof.*


<a id="lem-rotation"></a>


**Lemma 5C.3.** (Change of tree) [Source](../source.tex#L3591); [PDF p. 31](../source.pdf#page=31).


Let $T,T'$ have the same ordered leaves and root. The families $\{P^T_\lambda\}$ and $\{P^{T'}_\mu\}$ are related by an invertible matrix. The same holds for the splitting families.

**Proof.**

A rotation $((T_1T_2)T_3)\leftrightarrow(T_1(T_2T_3))$ is one of [Equation 5B.2](../paper.md#eq-r-aaa)--[Equation 5B.5](../paper.md#eq-r-mmm) applied at the three subtree roots. The first seven matrices are invertible monomial matrices; the last is invertible by [Lemma 4E.1](../paper.md#lem-fourier). Any tree can be changed to the left comb: rotate at the root until the right subtree is a leaf, then repeat on the left subtree. For splitting maps use [Lemma 5B.7](../paper.md#lem-splitting-relations).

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

 [D230](../diagram-index.md#d230)

 The lower tree projects $u$ onto its copy $\lambda$ of the simple $t$. The upper includes $t$ into the copy $\mu$ in $v$.


<a id="section-5d"></a>

### 5D. The presentation theorem

<!-- Source: source.tex line 3618; PDF page 31. -->


Cancellation gives the product of two tree pairs. Reassociation makes their span closed under tensor products.


<a id="prop-span"></a>


**Proposition 5D.1.** [Source](../source.tex#L3623); [PDF p. 31](../source.pdf#page=31).


For all words $u,v$, the maps in [Equation 5C.4](../paper.md#eq-normal-form) span $\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)$.

**Proof.**

Let $M(u,v)$ be the stated span. [Lemma 5C.2](../paper.md#lem-trees) puts the identities in $M$. The generating projections and inclusions also belong to $M$: use a one-vertex tree on one side and a strand on the other (the empty tree for a global-unit output).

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

 [D231](../diagram-index.md#d231); [D232](../diagram-index.md#d232); [D233](../diagram-index.md#d233)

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

 Change both grafted trees to the chosen combs by [Lemma 5C.3](../paper.md#lem-rotation). Each summand lies in $M$, also for a global-unit root.

*End of proof.*


<a id="thm-presentation"></a>


**Theorem 5D.3.** (Tree basis and equivalence) [Source](../source.tex#L3658); [PDF p. 32](../source.pdf#page=32).


For all words $u,v$, the tree pairs $E^t_{\mu,\lambda}$ form a basis of $\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)$. Evaluation is fully faithful and strong semigroupal, and induces $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))\simeq\mathcal C_S$, a monoidal equivalence when $S$ is a monoid. Moreover,


<a id="eq-hom-dimension"></a>


```latex
\begin{equation}
\dim\operatorname{Hom}_{\mathcal D(S;A,\chi,\tau)}(u,v)
 =\sum_{t\in\mathcal L}|\Lambda(u;t)|\,|\Lambda(v;t)|.
\end{equation}
```


**Proof.**

Put $\mathcal C=\mathcal C_S$. Evaluation is well-defined by [Lemma 5B.8](../paper.md#lem-evaluation). For a fixed tree, 

```latex
\mathcal E(w)\cong
 \bigoplus_{t\in\mathcal L}\ \bigoplus_{\lambda\in\Lambda(w;t)}t.
```

 The image of $I_\mu P_\lambda$ is the matrix unit from copy $\lambda$ to copy $\mu$ of $t$. These images form a basis of the target Hom-space. [Proposition 5D.1](../paper.md#prop-span) now proves that the functor is fully faithful and gives [Equation 5D.4](../paper.md#eq-hom-dimension).

Every simple of $\mathcal C$ is the image of its strand, or of the empty word for a global unit. The additive extension is therefore essentially surjective.

*End of proof.*

<a id="ai-statement-081"></a>


**Remark 5D.5.** [Source](../source.tex#L3684); [PDF p. 32](../source.pdf#page=32).


By [Theorem 5D.3](../paper.md#thm-presentation), every idempotent in $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ already splits, so no further completion by idempotents is needed. The diagram category remains strict; the nontrivial associators in $\mathcal C_S$ are recorded by the tensor maps of evaluation.


<a id="cor-pointed-embedding"></a>


**Proposition 5D.6.** (The black and local subcalculi) [Source](../source.tex#L3691); [PDF p. 32](../source.pdf#page=32).


The assignments $\mu_{s,t}\mapsto p_{st}^{st}$ and $\Delta_{s,t}\mapsto i_{st}^{st}$ give a fully faithful semigroupal functor $\mathcal P(S)\to\mathcal D(S;A,\chi,\tau)$, monoidal when $S$ is a monoid. Its additive image is $\operatorname{Vec}_S$. The local category $\operatorname{Add}(\mathcal D(A,\chi,\tau))$ embeds fully faithfully and semigroupally in $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ with image $\mathcal C_A$. Its empty word maps to $e$, so the inclusion preserves the ambient unit exactly when $S=A$.

**Proof.**

For a black word there is a unique admissible comb, with root the product of its leaves. Thus [Theorem 5D.3](../paper.md#thm-presentation) gives exactly the Hom-spaces in [Lemma 2D.3](../paper.md#lem-pointed-normal), with the same nonzero basis maps. The tensor relations restrict to [Equation 2C.2](../paper.md#eq-pointed-inverse) and [Equation 2C.3](../paper.md#eq-pointed-assoc) with $\omega=1$, so this is $\mathcal P(S)=\mathcal P(S,1)$. Apply [Theorem 2D.5](../paper.md#thm-pointed-equivalence). For the local inclusion, all roots and channels remain in $A\sqcup\{m\}$, so the same basis proves fullness and faithfulness. At the local empty word, its tensor maps are the identifications $eX\cong X\cong Xe$ in $\mathcal C_A$.

*End of proof.*


<a id="cor-simples"></a>


**Proposition 5D.7.** [Source](../source.tex#L3714); [PDF p. 32](../source.pdf#page=32).


The simples of $\operatorname{Add}(\mathcal D(S;A,\chi,\tau))$ are $S\sqcup\{m\}$. The unique positive real multiplicative dimension function on these rules is $d_{\mathrm{pos}}(s)=1$ and $d_{\mathrm{pos}}(m)=\sqrt N$. On the local fusion category these are the Frobenius--Perron dimensions $\operatorname{FPdim}(a)=1$ and $\operatorname{FPdim}(m)=\sqrt N$, distinct from categorical dimensions in $k$.

**Proof.**

The basis theorem gives one-dimensional endomorphism spaces for these labels and zero Hom-spaces between distinct labels. Every word splits into them by [Lemma 5C.2](../paper.md#lem-trees). Positivity and $sm=m$ force $d_{\mathrm{pos}}(s)=1$; then $m^2=\bigoplus_a a$ forces $d_{\mathrm{pos}}(m)^2=N$. Conversely these values respect all rules, and restrict to the positive dimension function of the local fusion ring.

*End of proof.*


<a id="section-5e"></a>

### 5E. Tensor products and mixed words

<!-- Source: source.tex line 3733; PDF page 32. -->


Counting the free channels in a comb gives the tensor powers of $m$.


<a id="prop-powers"></a>


**Proposition 5E.1.** [Source](../source.tex#L3737); [PDF p. 32](../source.pdf#page=32).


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

The even formula starts with the channel decomposition at $r=1$. Tensor with $m$ and use $am=m$ to obtain $N^r$ copies of $m$; tensor once more to obtain $N^r$ copies of each $a$. The case $s=0$ is $m$ itself. [Lemma 5C.2](../paper.md#lem-trees) supplies the decomposition maps, giving [Equation 5E.2](../paper.md#eq-end-powers). Equivalently, count the $r-1$ free comb labels at an even root and the $s$ free labels at the odd root $m$.

*End of proof.*

If a word contains a red strand, all black labels can be absorbed into red strands. The number of red strands then determines its decomposition.


<a id="prop-mixed-words"></a>


**Proposition 5E.3.** (Mixed words) [Source](../source.tex#L3766); [PDF p. 33](../source.pdf#page=33).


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

Fuse each maximal block of black labels, then absorb it into the next $m$, working from left to right. Absorb a terminal block into the last $m$. All these maps are invertible by [Equation 4A.3](../paper.md#eq-resolution); their composite defines $\kappa_w$.

For two pure black words use [Proposition 5D.6](../paper.md#cor-pointed-embedding); otherwise use [Proposition 5E.1](../paper.md#prop-powers). Two positive even powers have $N$ common roots, two odd powers have the single root $m$, and opposite parities have none. If one boundary is pure black and the other contains $2r>0$ red strands, their only possible common root is the black product. It contributes $N^{r-1}$ precisely when it lies in $A$. Summing products of multiplicities proves the formula. The tree matrix units, conjugated by the absorption maps, give bases for these Hom-spaces.

*End of proof.*


<a id="ex-ambient-mixed"></a>


**Example 5E.4.** (The idempotent boundary) [Source](../source.tex#L3800); [PDF p. 33](../source.pdf#page=33).


For $E_2=\{1,e\}$ with $e^2=e$ and $A=\{e\}$, the restricted rule is $mm=e$. Thus 

```latex
\operatorname{Hom}(1,mm)=0,\qquad \operatorname{Hom}(e,mm)=k\,\text{[D234]}.
```

 [D234](../diagram-index.md#d234)

 For $S=A=G_2=\{1,g\}$ with $g^2=1$, both black labels occur in $mm$. More generally, a proper group ideal in a monoid gives $\operatorname{Hom}(1,m^{2r})=\operatorname{Hom}(m^{2r},1)=0$ for $r>0$.


