# Chapter 5: Expressive IFDL Extensions

## Learning Objectives

By the end of this chapter, you should be able to:
1. Extend $\mathcal{IF}$-$\mathcal{ALC}$ with **role hierarchies** ($\mathcal{H}$), **transitive roles and role composition** ($\mathcal{S}$, $\mathcal{R}$), and **inverse roles** ($\mathcal{I}$) to form $\mathcal{IF}$-$\mathcal{SHI}$ and $\mathcal{IF}$-$\mathcal{SRI}$.
2. Formulate and evaluate **intuitionistic fuzzy qualified number restrictions** ($\mathcal{Q}$) using ordered sup-inf $L^*$-aggregation, yielding $\mathcal{IF}$-$\mathcal{SHIN}$ and $\mathcal{IF}$-$\mathcal{SHIQ}$.
3. Incorporate **nominals** ($\mathcal{O}$), **local reflexivity** ($\exists R.\text{Self}$), and **role characteristics** (disjointness, asymmetry, irreflexivity) to obtain the full expressive family $\mathcal{IF}$-$\mathcal{SROIQ}$.
4. Model vague numerical attributes using **intuitionistic fuzzy concrete domains and datatypes** ($\mathbf{D}$) with independent membership and non-membership functions.
5. Apply **intuitionistic fuzzy linguistic modifiers** (hedges such as `very` and `somewhat`) and prove their $L^*$-closure and monotonicity with respect to $\le_{L^*}$.
6. Compute step-by-step $(\mu, \nu, \pi)$ truth values across a **Financial Credit-Risk & Anti-Fraud Knowledge Graph**.

---

In Chapter 4, we established $\mathcal{IF}$-$\mathcal{ALC}$ as an intuitionistic fuzzy counterpart to the prototypical description logic $\mathcal{ALC}$. While $\mathcal{IF}$-$\mathcal{ALC}$ captures graded concept subsumption, explicit counter-evidence, and hesitation, real-world knowledge graphs—such as financial anti-fraud networks, corporate ownership graphs, and regulatory compliance ontologies—demand richer relational and numerical expressivity. We need to express that corporate control is *transitive*, that ownership has an *inverse*, that a shell company transfers funds to *at least two* high-risk entities, that an applicant's debt-to-income ratio is *borderline high*, or that an account belongs to a *very* high-risk applicant.

This chapter systematically extends $\mathcal{IF}$-$\mathcal{ALC}$ along the classical DL expressivity axes introduced in Chapter 2, culminating in $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ augmented with linguistic hedges. In accordance with our strict concept-before-use discipline, every constructor's syntax and $L^*$-semantics are formally defined before they are used in theorems, examples, or exercises.

```mermaid
flowchart BT
    IFALC["IF-ALC<br/>(Ch. 4)"] --> IFSH["IF-SH<br/>(+ Role Hierarchies H, Transitivity S)"]
    IFSH --> IFSHI["IF-SHI<br/>(+ Inverse Roles I)"]
    IFSHI --> IFSHIN["IF-SHIN<br/>(+ Unqualified Number Restrictions N)"]
    IFSHI --> IFSHIQ["IF-SHIQ<br/>(+ Qualified Number Restrictions Q)"]
    IFSHIN --> IFSHIQ
    IFSHIN --> IFSHOIN["IF-SHOIN<br/>(+ Nominals O)"]
    IFSHIQ --> IFSHOIQ["IF-SHOIQ<br/>(+ Nominals O)"]
    IFSHOIN --> IFSHOIQ
    IFSHOIQ --> IFSROIQ["IF-SROIQ<br/>(+ Complex Role Chains R, Self)"]
    IFSHOIN --> IFSROIQ
    IFSROIQ --> IFSROIQD["IF-SROIQ(D)<br/>(+ IF Concrete Domains D & Modifiers)"]
```

---

## 5.1 Role Hierarchies, Transitivity, and Inverse Roles ($\mathcal{IF}$-$\mathcal{SHI}$)

In classical DLs, the letter $\mathcal{H}$ denotes role hierarchies, $\mathcal{S}$ denotes $\mathcal{ALC}$ augmented with transitive roles, and $\mathcal{I}$ denotes inverse roles. In IFDL, role assertions $R^{\mathcal{I}}(x, y)$ take values in the lattice $L^* = \{(\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1\}$ equipped with the partial order $\le_{L^*}$, join $\sqcup^{L^*}$, meet $\sqcap^{L^*}$, negation $N^*$, $t$-norm $T^*$, $t$-conorm $S^*$, and implication $I^*$.

### 5.1.1 IF Role Hierarchies ($\mathcal{H}$)

A role hierarchy allows us to state that one binary relation implies another, possibly to a graded intuitionistic fuzzy degree.

**Definition 5.1 (IF Role Inclusion Axioms and $\mathcal{H}$).**
Let $N_R$ be the set of atomic role names, and let $R, S$ be role expressions. An **intuitionistic fuzzy role inclusion axiom (IF-RIA)** is an expression of the form
$$
\langle R \sqsubseteq S, (\mu, \nu) \rangle
$$
where $(\mu, \nu) \in L^*$. Given an IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ over $L^*$ and a chosen IF-implication $I^*$, $\mathcal{I}$ **satisfies** $\langle R \sqsubseteq S, (\mu, \nu) \rangle$, written $\mathcal{I} \models \langle R \sqsubseteq S, (\mu, \nu) \rangle$, if and only if
$$
\forall x, y \in \Delta^{\mathcal{I}}, \quad I^*\!\left(R^{\mathcal{I}}(x, y), \, S^{\mathcal{I}}(x, y)\right) \ge_{L^*} (\mu, \nu).
$$
When $(\mu, \nu) = (1, 0)$ under a residuated implication $I^*$ (where $I^*(a, b) = (1, 0) \iff a \le_{L^*} b$), this reduces to the crisp-threshold condition $R^{\mathcal{I}}(x, y) \le_{L^*} S^{\mathcal{I}}(x, y)$ for all $x, y \in \Delta^{\mathcal{I}}$. A finite set of IF-RIAs forms an **IF-RBox** $\mathcal{R}$.

### 5.1.2 IF Transitive Roles and Role Composition ($\mathcal{S}$, $\mathcal{R}$)

Many financial and organizational relations—such as corporate control or fund routing—propagate across chains of intermediaries. To formalize transitivity and general role chains, we first define the $L^*$-composition of two IF-roles.

**Definition 5.2 (IF Role Composition and Transitive Roles).**
Let $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ be an IF-interpretation over $L^*$, and let $T^*$ be an IF $t$-norm.
1. **IF Role Composition:** For any two roles $R, S$, their **sup-$T^*$ composition** $(R \circ S)^{\mathcal{I}} : \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}} \to L^*$ is defined for all $x, z \in \Delta^{\mathcal{I}}$ by
   $$
(R \circ S)^{\mathcal{I}}(x, z) = \bigsqcup_{y \in \Delta^{\mathcal{I}}}^{\, L^*} T^*\!\left(R^{\mathcal{I}}(x, y), \, S^{\mathcal{I}}(y, z)\right).
$$
2. **Complex Role Inclusion Axiom:** An **IF complex role inclusion axiom** is an expression $\langle R_1 \circ \dots \circ R_k \sqsubseteq S, (\mu, \nu) \rangle$ with $(\mu, \nu) \in L^*$, satisfied by $\mathcal{I}$ iff for all $x, z \in \Delta^{\mathcal{I}}$,
   $$
I^*\!\left((R_1 \circ \dots \circ R_k)^{\mathcal{I}}(x, z), \, S^{\mathcal{I}}(x, z)\right) \ge_{L^*} (\mu, \nu).
$$
3. **IF Transitive Role:** A role $R \in N_R$ is declared **transitive**, written $\text{Trans}(R)$, if $\mathcal{I}$ satisfies $\langle R \circ R \sqsubseteq R, (1, 0) \rangle$; under a residuated $I^*$, this requires that for all $x, y, z \in \Delta^{\mathcal{I}}$,
   $$
T^*\!\left(R^{\mathcal{I}}(x, y), \, R^{\mathcal{I}}(y, z)\right) \le_{L^*} R^{\mathcal{I}}(x, z).
$$

Adding transitive roles to $\mathcal{IF}$-$\mathcal{ALC}$ yields $\mathcal{IF}$-$\mathcal{S}$, and adding IF-RIAs yields $\mathcal{IF}$-$\mathcal{SH}$.

### 5.1.3 IF Inverse Roles ($\mathcal{I}$)

To reason bidirectionally—for example, moving from `corpA controlsEntity shellB` to `shellB controlledBy corpA`—we introduce inverse roles.

**Definition 5.3 (IF Inverse Roles and $\mathcal{IF}$-$\mathcal{SHI}$).**
For any atomic role $R \in N_R$, its **inverse role** $R^-$ has semantics defined in any IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ by
$$
(R^-)^{\mathcal{I}}(x, y) = R^{\mathcal{I}}(y, x) \quad \text{for all } x, y \in \Delta^{\mathcal{I}}.
$$
By convention, $(R^-)^- \equiv R$. Extending $\mathcal{IF}$-$\mathcal{SH}$ with inverse roles yields the logic **$\mathcal{IF}$-$\mathcal{SHI}$**.

Notice that $(R^-)^{\mathcal{I}}(x, y)$ preserves membership, non-membership, and hesitation identically because the pair $(\mu, \nu)$ is simply transposed across the ordered pair $(x, y)$.

#### Worked Example 5.1 (Transitive Control & Inverse Ownership in Anti-Fraud)

Consider a **Financial Credit-Risk & Anti-Fraud Knowledge Graph** with entities `corpA` (a holding company), `shellB` and `shellE` (intermediate offshore shells), `shellC` (a target subsidiary), and `acctD` (a flagged bank account). Let the product IF $t$-norm be
$$
T^*_{\text{prod}}\!\left((\mu_1, \nu_1), (\mu_2, \nu_2)\right) = (\mu_1 \mu_2, \, \nu_1 + \nu_2 - \nu_1 \nu_2).
$$

Suppose `controlsEntity` is declared transitive ($\text{Trans}(\text{controlsEntity})$), and we observe the following direct IF-role assertions:
- $\text{controlsEntity}^{\mathcal{I}}(\text{corpA}, \text{shellB}) = (0.85, 0.05)$ ($\pi = 0.10$)
- $\text{controlsEntity}^{\mathcal{I}}(\text{shellB}, \text{shellC}) = (0.70, 0.15)$ ($\pi = 0.15$)
- $\text{controlsEntity}^{\mathcal{I}}(\text{corpA}, \text{shellE}) = (0.60, 0.20)$ ($\pi = 0.20$)
- $\text{controlsEntity}^{\mathcal{I}}(\text{shellE}, \text{shellC}) = (0.90, 0.05)$ ($\pi = 0.05$)
- $\text{ownsAccount}^{\mathcal{I}}(\text{corpA}, \text{acctD}) = (0.90, 0.02)$ ($\pi = 0.08$)

Let us compute the inferred transitive degree of $(\text{controlsEntity} \circ \text{controlsEntity})^{\mathcal{I}}(\text{corpA}, \text{shellC})$:
1. **Path 1 ($\text{corpA} \to \text{shellB} \to \text{shellC}$):**
   $$
T^*_{\text{prod}}\!\left((0.85, 0.05), (0.70, 0.15)\right) = (0.85 \times 0.70, \, 0.05 + 0.15 - 0.05 \times 0.15) = (0.595, 0.1925),
$$
   with hesitation $\pi_1 = 1 - 0.595 - 0.1925 = 0.2125$.
2. **Path 2 ($\text{corpA} \to \text{shellE} \to \text{shellC}$):**
   $$
T^*_{\text{prod}}\!\left((0.60, 0.20), (0.90, 0.05)\right) = (0.60 \times 0.90, \, 0.20 + 0.05 - 0.20 \times 0.05) = (0.540, 0.240),
$$
   with hesitation $\pi_2 = 1 - 0.540 - 0.240 = 0.220$.
3. **Supremum ($\sqcup^{L^*}$) over all intermediate entities:**
   $$
(0.595, 0.1925) \sqcup^{L^*} (0.540, 0.240) = (\max(0.595, 0.540), \, \min(0.1925, 0.240)) = (0.595, 0.1925),
$$
   yielding $\pi = 0.2125$.

Because $\text{Trans}(\text{controlsEntity})$ holds, any model $\mathcal{I}$ must satisfy $\text{controlsEntity}^{\mathcal{I}}(\text{corpA}, \text{shellC}) \ge_{L^*} (0.595, 0.1925)$.

Now define $\text{ownedBy} \equiv \text{ownsAccount}^-$. By Definition 5.3,
$$
\text{ownedBy}^{\mathcal{I}}(\text{acctD}, \text{corpA}) = \text{ownsAccount}^{\mathcal{I}}(\text{corpA}, \text{acctD}) = (0.90, 0.02), \quad \pi = 0.08.
$$
Furthermore, if the IF-RBox contains $\langle \text{ownsAccount} \sqsubseteq \text{controlsEntity}, (1, 0) \rangle$, then $\text{controlsEntity}^{\mathcal{I}}(\text{corpA}, \text{acctD}) \ge_{L^*} (0.90, 0.02)$.

```mermaid
flowchart LR
    corpA["corpA<br/>(Holding Co.)"]
    shellB["shellB"]
    shellE["shellE"]
    shellC["shellC<br/>(Target Subsidiary)"]
    acctD["acctD<br/>(Flagged Account)"]

    corpA -->|"controlsEntity<br/>(0.85, 0.05, π=0.10)"| shellB
    shellB -->|"controlsEntity<br/>(0.70, 0.15, π=0.15)"| shellC
    corpA -->|"controlsEntity<br/>(0.60, 0.20, π=0.20)"| shellE
    shellE -->|"controlsEntity<br/>(0.90, 0.05, π=0.05)"| shellC
    corpA -.->|"trans. inferred<br/>(≥0.595, ≤0.1925)"| shellC
    corpA -->|"ownsAccount<br/>(0.90, 0.02, π=0.08)"| acctD
    acctD -.->|"ownedBy (ownsAccount⁻)<br/>(0.90, 0.02, π=0.08)"| corpA
```

---

## 5.2 Qualified Number Restrictions ($\mathcal{IF}$-$\mathcal{SHIN}$ / $\mathcal{IF}$-$\mathcal{SHIQ}$)

Anti-money-laundering (AML) rules frequently count distinct counterparties, such as flagging any entity that transfers funds to *at least two* high-risk entities. In classical DLs, qualified number restrictions $(\ge n \, R.C)$ and $(\le n \, R.C)$ require $R$ to be a **simple role** (neither transitive nor having a transitive sub-role) to preserve decidability. We adopt the same syntactic restriction in IFDL.

**Definition 5.4 (IF Qualified Number Restrictions: $\mathcal{Q}$ and $\mathcal{N}$).**
Let $R$ be a simple role, $C$ be a concept expression, and $n \in \mathbb{N}$ be a non-negative integer.
- An **IF at-least restriction** $(\ge n \, R.C)$ and an **IF at-most restriction** $(\le n \, R.C)$ are concept expressions whose $L^*$-semantics in $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ are defined for every $x \in \Delta^{\mathcal{I}}$ by:
  $$
(\ge n \, R.C)^{\mathcal{I}}(x) = \bigsqcup_{\substack{S \subseteq \Delta^{\mathcal{I}} \\ |S| = n}}^{\, L^*} \left( \sqcap_{y \in S}^{\, L^*} T^*\!\left(R^{\mathcal{I}}(x, y), \, C^{\mathcal{I}}(y)\right) \right)
$$
  $$
(\le n \, R.C)^{\mathcal{I}}(x) = \sqcap_{\substack{S \subseteq \Delta^{\mathcal{I}} \\ |S| = n + 1}}^{\, L^*} \left( \bigsqcup_{y \in S}^{\, L^*} N^*\!\left(T^*\!\left(R^{\mathcal{I}}(x, y), \, C^{\mathcal{I}}(y)\right)\right) \right)
$$
  where $\bigsqcup_{\emptyset}^{L^*} = (0, 1)$ and $\sqcap_{\emptyset}^{L^*} = (1, 0)$ (so $(\ge 0 \, R.C)^{\mathcal{I}}(x) = (1, 0)$, and if $|\Delta^{\mathcal{I}}| \le n$ then $(\le n \, R.C)^{\mathcal{I}}(x) = (1, 0)$).
- When $C = \top$, these reduce to **unqualified number restrictions** $(\ge n \, R)$ and $(\le n \, R)$ (letter $\mathcal{N}$).

Adding $\mathcal{Q}$ (resp. $\mathcal{N}$) to $\mathcal{IF}$-$\mathcal{SHI}$ yields **$\mathcal{IF}$-$\mathcal{SHIQ}$** (resp. **$\mathcal{IF}$-$\mathcal{SHIN}$**).

Notice the clean De Morgan duality between at-least and at-most restrictions:
$$
N^*\!\left((\ge n+1 \, R.C)^{\mathcal{I}}(x)\right) = (\le n \, R.C)^{\mathcal{I}}(x).
$$
Intuitively, $(\ge n \, R.C)^{\mathcal{I}}(x)$ evaluates the $n$-th strongest distinct $R$-neighbor $y$ belonging to $C$ under the $\le_{L^*}$ ordering (when the $T^*$-values are linearly comparable), or more generally the supremum over all $n$-element witness sets $S$ of the weakest link in $S$.

#### Worked Example 5.2 (Counting High-Risk Counterparties)

Suppose `corpA` transfers funds (`transfersTo`, a simple role) to three distinct entities: `shellB`, `shellC`, and `vendorF`. Under $T^*_{\text{prod}}$, we have:
- `shellB`: $\text{transfersTo}^{\mathcal{I}}(\text{corpA}, \text{shellB}) = (0.90, 0.05)$, $\text{HighRiskEntity}^{\mathcal{I}}(\text{shellB}) = (0.80, 0.10)$.
  $$
T^*_{\text{prod}}((0.90, 0.05), (0.80, 0.10)) = (0.72, \, 0.05 + 0.10 - 0.005) = (0.72, 0.145), \quad \pi = 0.135.
$$
- `shellC`: $\text{transfersTo}^{\mathcal{I}}(\text{corpA}, \text{shellC}) = (0.60, 0.20)$, $\text{HighRiskEntity}^{\mathcal{I}}(\text{shellC}) = (0.75, 0.15)$.
  $$
T^*_{\text{prod}}((0.60, 0.20), (0.75, 0.15)) = (0.45, \, 0.20 + 0.15 - 0.03) = (0.45, 0.32), \quad \pi = 0.23.
$$
- `vendorF`: $\text{transfersTo}^{\mathcal{I}}(\text{corpA}, \text{vendorF}) = (0.85, 0.10)$, $\text{HighRiskEntity}^{\mathcal{I}}(\text{vendorF}) = (0.20, 0.70)$.
  $$
T^*_{\text{prod}}((0.85, 0.10), (0.20, 0.70)) = (0.17, \, 0.10 + 0.70 - 0.07) = (0.17, 0.73), \quad \pi = 0.10.
$$

Now we evaluate $(\ge 2 \, \text{transfersTo}.\text{HighRiskEntity})^{\mathcal{I}}(\text{corpA})$ by taking the meet $\sqcap^{L^*}$ over each $2$-element subset $S$:
- $S_1 = \{\text{shellB}, \text{shellC}\}$: $(0.72, 0.145) \sqcap^{L^*} (0.45, 0.32) = (0.45, 0.32)$.
- $S_2 = \{\text{shellB}, \text{vendorF}\}$: $(0.72, 0.145) \sqcap^{L^*} (0.17, 0.73) = (0.17, 0.73)$.
- $S_3 = \{\text{shellC}, \text{vendorF}\}$: $(0.45, 0.32) \sqcap^{L^*} (0.17, 0.73) = (0.17, 0.73)$.

Taking the supremum $\sqcup^{L^*}$ over $S_1, S_2, S_3$:
$$
(\ge 2 \, \text{transfersTo}.\text{HighRiskEntity})^{\mathcal{I}}(\text{corpA}) = (0.45, 0.32), \quad \pi = 0.23.
$$
Thus, `corpA` satisfies the AML trigger of transferring to at least two high-risk entities with membership $0.45$, non-membership $0.32$, and hesitation $0.23$.

---

## 5.3 Nominals and $\mathcal{IF}$-$\mathcal{SROIQ}$

In many compliance ontologies, we must refer to specific named individuals inside concept expressions—for instance, "entities that transfer funds to the sanctioned watchlist entity `WatchlistEntity_X`"—and enforce structural constraints such as irreflexivity (no entity can be its own parent company) or local reflexivity (wash-trading detection, where an entity transfers funds to itself).

**Definition 5.5 (IF Nominals, Local Reflexivity, and $\mathcal{IF}$-$\mathcal{SROIQ}$).**
Let $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ be an IF-interpretation over $L^*$, $a \in N_I$ an individual name, and $R, S \in N_R$ simple roles.
1. **IF Nominal ($\mathcal{O}$):** For any $a \in N_I$, the nominal concept $\{a\}$ has crisp singleton semantics in $L^*$:
   $$
\{a\}^{\mathcal{I}}(x) = \begin{cases} (1, 0) & \text{if } x = a^{\mathcal{I}}, \\ (0, 1) & \text{if } x \neq a^{\mathcal{I}}. \end{cases}
$$
2. **Local Reflexivity ($\text{Self}$):** The concept $\exists R.\text{Self}$ is interpreted for every $x \in \Delta^{\mathcal{I}}$ by
   $$
(\exists R.\text{Self})^{\mathcal{I}}(x) = R^{\mathcal{I}}(x, x).
$$
3. **IF Role Characteristics (in the RBox $\mathcal{R}$):**
   - **Disjoint Roles:** $\text{Dis}(R, S)$ is satisfied by $\mathcal{I}$ iff $\forall x, y \in \Delta^{\mathcal{I}}, \, T^*(R^{\mathcal{I}}(x, y), S^{\mathcal{I}}(x, y)) = (0, 1)$ (or, in graded form $\langle \text{Dis}(R, S), (\mu, \nu) \rangle$, $N^*(T^*(R^{\mathcal{I}}(x, y), S^{\mathcal{I}}(x, y))) \ge_{L^*} (\mu, \nu)$).
   - **Irreflexive Role:** $\text{Irr}(R)$ is satisfied by $\mathcal{I}$ iff $\forall x \in \Delta^{\mathcal{I}}, \, R^{\mathcal{I}}(x, x) = (0, 1)$.
   - **Asymmetric Role:** $\text{Asy}(R)$ is satisfied by $\mathcal{I}$ iff $\forall x, y \in \Delta^{\mathcal{I}}, \, T^*(R^{\mathcal{I}}(x, y), R^{\mathcal{I}}(y, x)) = (0, 1)$.
   - **Symmetric Role:** $\text{Sym}(R)$ is satisfied by $\mathcal{I}$ iff $\forall x, y \in \Delta^{\mathcal{I}}, \, R^{\mathcal{I}}(x, y) = R^{\mathcal{I}}(y, x)$.

Combining $\mathcal{IF}$-$\mathcal{SHIQ}$ with nominals ($\mathcal{O}$), complex role chains ($\mathcal{R}$, Def. 5.2), local reflexivity, and the above role characteristics yields **$\mathcal{IF}$-$\mathcal{SROIQ}$** (subject to the standard regularity condition on the RBox $\mathcal{R}$ to ensure decidability, as in classical $\mathcal{SROIQ}$).

#### Worked Example 5.3 (Sanctioned Watchlists and Wash-Trading Detection)

In our anti-fraud ontology:
- **Sanctioned Counterparty Rule:** We can define a concept for entities interacting with a specific sanctioned individual `WatchlistEntity_X` using a nominal:
  $$
\text{SanctionedExposure} \equiv \exists \text{transfersTo}.\{\text{WatchlistEntity\_X}\}.
$$
  Since $\{\text{WatchlistEntity\_X}\}^{\mathcal{I}}(y) = (1, 0)$ only when $y = \text{WatchlistEntity\_X}^{\mathcal{I}}$ and $(0, 1)$ otherwise, the existential supremum collapses to $\text{transfersTo}^{\mathcal{I}}(x, \text{WatchlistEntity\_X}^{\mathcal{I}})$.
- **Wash-Trading Detection:** Circular self-transfers are captured by $\exists \text{transfersTo}.\text{Self}$. If $\text{transfersTo}^{\mathcal{I}}(\text{shellB}, \text{shellB}) = (0.82, 0.08)$, then $(\exists \text{transfersTo}.\text{Self})^{\mathcal{I}}(\text{shellB}) = (0.82, 0.08)$ ($\pi = 0.10$), flagging `shellB` for probable wash trading. Conversely, `controlsEntity` may be constrained by $\text{Irr}(\text{controlsEntity})$ so no entity is modeled as controlling itself.

---

## 5.4 Intuitionistic Fuzzy Concrete Domains and Datatypes

Real-world credit-risk models rely heavily on numerical attributes—credit scores, transaction amounts, and debt-to-income (DTI) ratios—where thresholds are inherently vague and borderline values carry epistemic hesitation.

**Definition 5.6 (IF Concrete Domains and Datatypes ($\mathbf{D}$)).**
An **intuitionistic fuzzy concrete domain** is a pair $\mathbf{D} = (\Delta_{\mathbf{D}}, \Phi_{\mathbf{D}})$, where $\Delta_{\mathbf{D}}$ is a concrete domain (e.g., $\mathbb{R}$ or $\mathbb{Z}$) and $\Phi_{\mathbf{D}}$ is a set of **IF-datatype predicates**. Each predicate $d \in \Phi_{\mathbf{D}}$ is associated with a pair of functions $(\mu_d, \nu_d) : \Delta_{\mathbf{D}} \to [0, 1]^2$ such that $\mu_d(v) + \nu_d(v) \le 1$ for all $v \in \Delta_{\mathbf{D}}$ (i.e., $(\mu_d(v), \nu_d(v)) \in L^*$).

Let $N_F$ be a set of **concrete feature roles** (functional data properties). In an IF-interpretation $\mathcal{I}$, each $f \in N_F$ is interpreted as a partial function $f^{\mathcal{I}} : \Delta^{\mathcal{I}} \to \Delta_{\mathbf{D}}$ (or more generally an $L^*$-valued relation into $\Delta_{\mathbf{D}}$; here we use the standard crisp functional feature $f^{\mathcal{I}}(x) \in \Delta_{\mathbf{D}}$). The **IF concrete concept** $\exists f.d$ has semantics:
$$
(\exists f.d)^{\mathcal{I}}(x) = \begin{cases} (\mu_d(f^{\mathcal{I}}(x)), \, \nu_d(f^{\mathcal{I}}(x))) & \text{if } f^{\mathcal{I}}(x) \text{ is defined}, \\ (0, 1) & \text{otherwise.} \end{cases}
$$

Extending $\mathcal{IF}$-$\mathcal{SROIQ}$ with IF concrete domains yields **$\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$**.

Typical IF-datatype predicates use **trapezoidal** or **triangular** membership and non-membership functions that leave a non-zero hesitation margin $\pi_d(v) = 1 - \mu_d(v) - \nu_d(v)$ in borderline regions.

#### Worked Example 5.4 (IF-Datatype `HighDebtRatio` and `HighTransactionAmount`)

Let $\Delta_{\mathbf{D}} = \mathbb{R}_{\ge 0}$, and let `hasDebtToIncomeRatio` $\in N_F$ map each loan applicant to their debt-to-income ratio $v \in [0, 1]$. We define the IF-datatype predicate `HighDebtRatio` by two piecewise-linear ramp functions:
$$
\mu_{\text{HighDebtRatio}}(v) = \begin{cases} 0 & v \le 0.35, \\ \dfrac{v - 0.35}{0.25} & 0.35 < v < 0.60, \\ 1 & v \ge 0.60, \end{cases} \qquad \nu_{\text{HighDebtRatio}}(v) = \begin{cases} 1 & v \le 0.25, \\ \dfrac{0.50 - v}{0.25} & 0.25 < v < 0.50, \\ 0 & v \ge 0.50. \end{cases}
$$
Let us verify that $\mu(v) + \nu(v) \le 1$ for all $v \ge 0$. In the overlap interval $(0.35, 0.50)$,
$$
\mu(v) + \nu(v) = \frac{v - 0.35}{0.25} + \frac{0.50 - v}{0.25} = \frac{0.15}{0.25} = 0.60 \le 1,
$$
creating a constant hesitation margin $\pi = 0.40$ across the borderline band $(0.35, 0.50)$. Outside this interval, one of $\mu(v)$ or $\nu(v)$ is $0$ and the other lies in $[0, 1]$, so $\mu(v) + \nu(v) \le 1$ everywhere.

Now consider `applicantK` with $\text{hasDebtToIncomeRatio}^{\mathcal{I}}(\text{applicantK}) = 0.45$:
- $\mu_{\text{HighDebtRatio}}(0.45) = \dfrac{0.45 - 0.35}{0.25} = 0.40$,
- $\nu_{\text{HighDebtRatio}}(0.45) = \dfrac{0.50 - 0.45}{0.25} = 0.20$,
- $\pi_{\text{HighDebtRatio}}(0.45) = 1 - 0.40 - 0.20 = 0.40$.

Thus, $(\exists \text{hasDebtToIncomeRatio}.\text{HighDebtRatio})^{\mathcal{I}}(\text{applicantK}) = (0.40, 0.20)$ with $\pi = 0.40$. Similarly, a concrete feature `hasCreditScore` with a triangular/trapezoidal IF-datatype `PoorCreditScore` or `hasTransactionAmount` with `LargeWireAmount` can be combined in complex concepts such as
$$
\text{SuspiciousTransaction} \equiv \exists \text{hasTransactionAmount}.\text{LargeWireAmount} \sqcap \exists \text{transfersTo}.\text{HighRiskEntity}.
$$

---

## 5.5 Linguistic Modifiers (Hedges) in IFDL

Expert risk analysts frequently qualify concepts using linguistic hedges such as `very` (concentration) or `somewhat` (dilation). In IFDL, a linguistic modifier transforms an $L^*$-value while preserving the lattice constraint $\mu + \nu \le 1$ and respecting the partial order $\le_{L^*}$.

**Definition 5.7 (IF Linguistic Modifiers / Hedges).**
An **intuitionistic fuzzy linguistic modifier** (or **hedge**) is a unary operator $m : L^* \to L^*$ that is monotone with respect to $\le_{L^*}$ and preserves the extremal bounds $m(0, 1) = (0, 1)$ and $m(1, 0) = (1, 0)$. Given a concept $C$, the modified concept $m(C)$ has semantics
$$
(m(C))^{\mathcal{I}}(x) = m\!\left(C^{\mathcal{I}}(x)\right) \quad \text{for all } x \in \Delta^{\mathcal{I}}.
$$
Two canonical parametric hedges are:
1. **Concentration (`very`):**
   $$
m_{\text{very}}(\mu, \nu) = \left(\mu^2, \, 1 - (1 - \nu)^2\right) = \left(\mu^2, \, 2\nu - \nu^2\right).
$$
2. **Dilation (`somewhat`):**
   $$
m_{\text{somewhat}}(\mu, \nu) = \left(\sqrt{\mu}, \, 1 - \sqrt{1 - \nu}\right).
$$

Notice that $m_{\text{very}}$ decreases membership ($\mu^2 \le \mu$) and increases non-membership ($1 - (1 - \nu)^2 \ge \nu$), making the concept stricter, whereas $m_{\text{somewhat}}$ increases membership ($\sqrt{\mu} \ge \mu$) and decreases non-membership ($1 - \sqrt{1 - \nu} \le \nu$), making the concept more permissive.

### Monotonicity and $L^*$-Closure

Before using role composition and linguistic modifiers inside complex concept expressions and reasoning algorithms, we must verify that they always produce valid elements of $L^*$ and respect the lattice ordering $\le_{L^*}$.

**Proposition 5.1 ($L^*$-Closure and Monotonicity of IF Role Composition and IF Modifiers).**
Let $L^* = \{(\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1\}$ with order $\le_{L^*}$, and let $T^*$ be an IF $t$-norm (monotone in both arguments w.r.t. $\le_{L^*}$ and closed in $L^*$).
1. **IF Role Composition:** For any IF-interpretations $\mathcal{I}, \mathcal{I}'$ over $\Delta$, if $R^{\mathcal{I}}(x, y) \le_{L^*} R'^{\mathcal{I}'}(x, y)$ and $S^{\mathcal{I}}(y, z) \le_{L^*} S'^{\mathcal{I}'}(y, z)$ for all $x, y, z \in \Delta$, then $(R \circ S)^{\mathcal{I}}(x, z) \in L^*$ and $(R \circ S)^{\mathcal{I}}(x, z) \le_{L^*} (R' \circ S')^{\mathcal{I}'}(x, z)$.
2. **IF Linguistic Modifiers:** Both $m_{\text{very}}$ and $m_{\text{somewhat}}$ map $L^*$ into $L^*$ and are monotone with respect to $\le_{L^*}$; that is, if $(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2)$, then $m(\mu_1, \nu_1) \le_{L^*} m(\mu_2, \nu_2)$ for $m \in \{m_{\text{very}}, m_{\text{somewhat}}\}$.

*Proof.*
1. **Closure of $R \circ S$:** For each $y \in \Delta$, $T^*(R^{\mathcal{I}}(x, y), S^{\mathcal{I}}(y, z)) \in L^*$ because $T^*$ is closed on $L^*$. Since $L^*$ is a complete lattice under $\le_{L^*}$, the supremum $\bigsqcup_{y \in \Delta}^{L^*} T^*(R^{\mathcal{I}}(x, y), S^{\mathcal{I}}(y, z))$ exists and belongs to $L^*$.
   **Monotonicity of $R \circ S$:** By monotonicity of $T^*$, for every $y \in \Delta$,
   $$
T^*(R^{\mathcal{I}}(x, y), S^{\mathcal{I}}(y, z)) \le_{L^*} T^*(R'^{\mathcal{I}'}(x, y), S'^{\mathcal{I}'}(y, z)).
$$
   Taking the lattice supremum $\bigsqcup_{y \in \Delta}^{L^*}$ on both sides preserves $\le_{L^*}$, yielding $(R \circ S)^{\mathcal{I}}(x, z) \le_{L^*} (R' \circ S')^{\mathcal{I}'}(x, z)$.

2. **Closure of $m_{\text{very}}$:** Let $(\mu, \nu) \in L^*$, so $\mu \le 1 - \nu$ and $\mu, \nu \in [0, 1]$. Then $\mu^2 \in [0, 1]$, $1 - (1 - \nu)^2 \in [0, 1]$, and
   $$
\mu^2 + \left(1 - (1 - \nu)^2\right) \le (1 - \nu)^2 + 1 - (1 - \nu)^2 = 1,
$$
   so $m_{\text{very}}(\mu, \nu) \in L^*$.
   **Monotonicity of $m_{\text{very}}$:** Suppose $(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2)$, i.e., $\mu_1 \le \mu_2$ and $\nu_1 \ge \nu_2$. On $[0, 1]$, squaring is non-decreasing, so $\mu_1^2 \le \mu_2^2$. Also $1 - \nu_1 \le 1 - \nu_2$, so $(1 - \nu_1)^2 \le (1 - \nu_2)^2$, which implies $1 - (1 - \nu_1)^2 \ge 1 - (1 - \nu_2)^2$. Hence $m_{\text{very}}(\mu_1, \nu_1) \le_{L^*} m_{\text{very}}(\mu_2, \nu_2)$.

   **Closure of $m_{\text{somewhat}}$:** For $(\mu, \nu) \in L^*$, we have $\sqrt{\mu} \in [0, 1]$, $1 - \sqrt{1 - \nu} \in [0, 1]$, and since $\mu \le 1 - \nu$ implies $\sqrt{\mu} \le \sqrt{1 - \nu}$,
   $$
\sqrt{\mu} + \left(1 - \sqrt{1 - \nu}\right) \le \sqrt{1 - \nu} + 1 - \sqrt{1 - \nu} = 1,
$$
   so $m_{\text{somewhat}}(\mu, \nu) \in L^*$.
   **Monotonicity of $m_{\text{somewhat}}$:** If $\mu_1 \le \mu_2$ and $\nu_1 \ge \nu_2$, then $\sqrt{\mu_1} \le \sqrt{\mu_2}$ and $\sqrt{1 - \nu_1} \le \sqrt{1 - \nu_2}$, whence $1 - \sqrt{1 - \nu_1} \ge 1 - \sqrt{1 - \nu_2}$. Thus $m_{\text{somewhat}}(\mu_1, \nu_1) \le_{L^*} m_{\text{somewhat}}(\mu_2, \nu_2)$. $\blacksquare$

#### Worked Example 5.5 (Linguistic Hedges on Applicant Risk Profiles)

Suppose `applicantK` has been evaluated as:
- $\text{HighRiskApplicant}^{\mathcal{I}}(\text{applicantK}) = (0.70, 0.10)$ ($\pi = 0.20$),
- $\text{ReliablePayer}^{\mathcal{I}}(\text{applicantK}) = (0.64, 0.19)$ ($\pi = 0.17$).

Applying our two hedges from Definition 5.7:
1. **Concentration (`very HighRiskApplicant`):**
   $$
m_{\text{very}}(0.70, 0.10) = \left(0.70^2, \, 1 - (1 - 0.10)^2\right) = (0.49, \, 1 - 0.81) = (0.49, 0.19),
$$
   with $\pi = 1 - 0.49 - 0.19 = 0.32$. Notice that concentrating `HighRiskApplicant` reduces membership from $0.70$ to $0.49$ and raises non-membership from $0.10$ to $0.19$.
2. **Dilation (`somewhat ReliablePayer`):**
   $$
m_{\text{somewhat}}(0.64, 0.19) = \left(\sqrt{0.64}, \, 1 - \sqrt{1 - 0.19}\right) = (0.80, \, 1 - 0.90) = (0.80, 0.10),
$$
   with $\pi = 1 - 0.80 - 0.10 = 0.10$. Dilating `ReliablePayer` boosts membership from $0.64$ to $0.80$ and lowers non-membership from $0.19$ to $0.10$.

---

## 5.6 Summary & Exercises

### Chapter Summary

In this chapter, we extended $\mathcal{IF}$-$\mathcal{ALC}$ to the full expressive family of intuitionistic fuzzy description logics up to $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ with linguistic modifiers:
- **Role Hierarchies ($\mathcal{H}$), Transitivity ($\mathcal{S}$), and Composition ($\mathcal{R}$):** Graded role inclusions $\langle R \sqsubseteq S, (\mu, \nu) \rangle$ are evaluated via $I^*$, while role composition $(R \circ S)^{\mathcal{I}}(x, z)$ aggregates intermediate paths using sup-$T^*$ over $L^*$.
- **Inverse Roles ($\mathcal{I}$):** $(R^-)^{\mathcal{I}}(x, y) = R^{\mathcal{I}}(y, x)$ enables bidirectional traversal without altering $(\mu, \nu, \pi)$ values.
- **Qualified Number Restrictions ($\mathcal{Q}$):** $(\ge n \, R.C)$ and $(\le n \, R.C)$ use dual sup-inf and inf-sup $L^*$-aggregations over $n$-element and $(n+1)$-element subsets of distinct domain elements, preserving De Morgan duality.
- **Nominals ($\mathcal{O}$) and $\mathcal{IF}$-$\mathcal{SROIQ}$:** Crisp singleton nominals $\{a\}$, local reflexivity $\exists R.\text{Self}$, and role characteristics (disjointness, irreflexivity, asymmetry, symmetry) complete the relational expressivity of $\mathcal{IF}$-$\mathcal{SROIQ}$.
- **IF Concrete Domains ($\mathbf{D}$) and Hedges:** IF-datatypes $(\mu_d, \nu_d)$ model numerical attributes with explicit hesitation bands, while linguistic modifiers (`very`, `somewhat`) transform $L^*$-degrees monotonically while preserving $L^*$-closure.

### Exercises

1. **Transitive Composition Under Different $t$-Norms:**
   Using the graph in Worked Example 5.1, recompute $(\text{controlsEntity} \circ \text{controlsEntity})^{\mathcal{I}}(\text{corpA}, \text{shellC})$ using the Zadeh/Gödel IF $t$-norm $T^*_{\min}((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\min(\mu_1, \mu_2), \max(\nu_1, \nu_2))$. Compare the resulting $(\mu, \nu, \pi)$ triple with the $T^*_{\text{prod}}$ result $(0.595, 0.1925, 0.2125)$.

2. **Qualified Number Restrictions and Duality:**
   Using the data in Worked Example 5.2, compute $(\le 1 \, \text{transfersTo}.\text{HighRiskEntity})^{\mathcal{I}}(\text{corpA})$ directly from Definition 5.4, and verify that it equals $N^*((\ge 2 \, \text{transfersTo}.\text{HighRiskEntity})^{\mathcal{I}}(\text{corpA}))$.

3. **IF-Datatype Design:**
   Design an IF-datatype predicate `LowCreditScore` over credit scores $v \in [300, 850]$ using piecewise-linear functions $(\mu(v), \nu(v))$ such that $\mu(v) = 1$ for $v \le 550$, $\nu(v) = 1$ for $v \ge 700$, and there is a non-zero hesitation band for $v \in (580, 660)$. Evaluate `LowCreditScore` at $v = 620$ and verify $\mu + \nu \le 1$.

4. **Properties of IF Linguistic Modifiers:**
   Prove that for any $(\mu, \nu) \in L^*$:
   $$
m_{\text{very}}(\mu, \nu) \le_{L^*} (\mu, \nu) \le_{L^*} m_{\text{somewhat}}(\mu, \nu).
$$
   Check whether $m_{\text{very}}(m_{\text{somewhat}}(\mu, \nu)) = (\mu, \nu)$ holds in general.

5. **Modeling with $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$:**
   Express the following anti-fraud policy as an $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ axiom or concept definition: *"Any shell company that is controlled by a very high-risk applicant, transfers funds to at least three distinct high-risk entities, or has a large wire transaction to `WatchlistEntity_X`, is a suspicious entity with confidence at least $(0.85, 0.05)$."*

6. **Inverse and Asymmetric Roles:**
   Show that if $\text{Asy}(R)$ holds in an IF-interpretation $\mathcal{I}$ under $T^*_{\min}$, then for all $x, y \in \Delta^{\mathcal{I}}$, either $R^{\mathcal{I}}(x, y) = (0, 1)$ or $(R^-)^{\mathcal{I}}(x, y) = (0, 1)$ (or both). Does this still hold if $T^*$ is the Łukasiewicz IF $t$-norm $T^*_{\text{Łuk}}((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\max(0, \mu_1 + \mu_2 - 1), \min(1, \nu_1 + \nu_2))$? Explain why or provide a counterexample.

---

[← Previous: Chapter 4](./chapter-04-syntax-and-semantics-of-if-alc.md) | [Table of Contents](./README.md) | [Next: Chapter 6 →](./chapter-06-reasoning-tasks-and-tableau-algorithms.md)
