# Chapter 6: Reasoning Tasks and Tableau Algorithms

## Learning Objectives

By the end of this chapter, you will be able to:

1. **Formulate** the core automated reasoning tasks for $\mathcal{IF}$-$\mathcal{ALC}$ knowledge bases—consistency, concept satisfiability, subsumption, and instance checking—and **compute** Best Intuitionistic Fuzzy Degree Bounds (BIFB: $\text{glb}$ and $\text{lub}$).
2. **Reduce** IF-subsumption, IF-instance checking, and BIFB optimization queries to IF-KB consistency checks.
3. **Transform** arbitrary $\mathcal{IF}$-$\mathcal{ALC}$ concepts and IF-GCIs into Negation Normal Form (NNF) under standard negation $N^*_s$.
4. **Construct** an IF-completion forest $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ and **apply** the $\mathcal{IF}$-$\mathcal{ALC}$ tableau expansion rules under Zadeh ($T^*_{\min}, S^*_{\max}$) and Łukasiewicz ($T^*_{L}, S^*_{L}$) semantics, together with clash and blocking conditions.
5. **Prove** termination, soundness, and completeness of the $\mathcal{IF}$-$\mathcal{ALC}$ tableau calculus.
6. **Translate** the symbolic constraint system $\mathcal{C}$ of a clash-free, complete forest into a Mixed-Integer Linear Program (MILP) to decide consistency and solve BIFB queries.

---

## 6.1 Formal Reasoning Tasks in $\mathcal{IF}$-$\mathcal{ALC}$

In Chapters 4 and 5, we established the syntax and $L^*$-valued semantics of $\mathcal{IF}$-$\mathcal{ALC}$ and its expressive extensions. Defining a logic, however, is only half the story: to power clinical decision-support systems, autonomous perception pipelines, or risk engines, we need **automated reasoning algorithms** that derive implicit consequences from an explicit knowledge base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$.

Before designing algorithms, we must formally specify the decision and optimization problems they solve.

**Definition 6.1 (Formal Reasoning Tasks in $\mathcal{IF}$-$\mathcal{ALC}$).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be an $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base over a fixed IF logic tuple $(T^*, S^*, N^*, I^*)$, let $C, D$ be $\mathcal{IF}$-$\mathcal{ALC}$ concepts, let $a \in N_I$ be an individual name, and let $(\mu, \nu) \in L^*$ be an intuitionistic fuzzy degree.

1. **IF-KB Consistency (Satisfiability):** $\mathcal{K}$ is **consistent** (or **satisfiable**) if there exists at least one IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ such that $\mathcal{I} \models \mathcal{K}$.
2. **IF-Concept Satisfiability:** $C$ is **$L^*$-satisfiable to degree $(\mu, \nu)$** with respect to $\mathcal{K}$ if there exists a model $\mathcal{I} \models \mathcal{K}$ and a domain element $x \in \Delta^{\mathcal{I}}$ such that $C^{\mathcal{I}}(x) \ge_{L^*} (\mu, \nu)$.
3. **IF-Subsumption:** $D$ **subsumes** $C$ to degree $(\mu, \nu)$ with respect to $\mathcal{K}$, written $\mathcal{K} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$, if every model $\mathcal{I} \models \mathcal{K}$ satisfies $\mathcal{I} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$; that is,
   $$
I^*\bigl(C^{\mathcal{I}}(x),\, D^{\mathcal{I}}(x)\bigr) \ge_{L^*} (\mu, \nu) \quad \text{for all } x \in \Delta^{\mathcal{I}}.
$$
4. **IF-Instance Checking:** Individual $a$ is an **instance** of $C$ to degree at least $(\mu, \nu)$ (respectively, at most $(\mu, \nu)$) with respect to $\mathcal{K}$, written $\mathcal{K} \models \langle C(a) \succeq (\mu, \nu) \rangle$ (respectively, $\mathcal{K} \models \langle C(a) \preceq (\mu, \nu) \rangle$), if every model $\mathcal{I} \models \mathcal{K}$ satisfies $C^{\mathcal{I}}(a^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$ (respectively, $C^{\mathcal{I}}(a^{\mathcal{I}}) \le_{L^*} (\mu, \nu)$).

### Worked Example 6.1: ICU Emergency Admission Triage Knowledge Base

Consider a hospital Emergency Department (ED) triage ontology $\mathcal{K}_{\text{ICU}} = (\mathcal{T}_{\text{ICU}}, \mathcal{A}_{\text{ICU}})$ over signature $\Sigma = (N_C, N_R, N_I)$ with:
- $N_C = \{\text{AcuteHypoxemia}, \text{ElevatedLactate}, \text{OrganDysfunction}, \text{UrgentICUAdmission}\}$
- $N_R = \{\text{hasLabMarker}\}$
- $N_I = \{\text{patient\_alex}, \text{lactate\_reading}\}$

The knowledge base encodes two clinical guidelines and three patient observations:

- **IF-TBox $\mathcal{T}_{\text{ICU}}$:**
  1. $\langle \text{AcuteHypoxemia} \sqcap \exists \text{hasLabMarker}.\text{ElevatedLactate} \sqsubseteq \text{OrganDysfunction},\; (0.85, 0.05) \rangle$
     *(Combined hypoxemia and elevated lactate strongly indicate organ dysfunction, with rare false-positive exceptions $\nu = 0.05$ and clinical margin $\pi = 0.10$.)*
  2. $\langle \text{OrganDysfunction} \sqsubseteq \text{UrgentICUAdmission},\; (0.90, 0.05) \rangle$
     *(Organ dysfunction warrants urgent ICU admission with high confidence.)*

- **IF-ABox $\mathcal{A}_{\text{ICU}}$:**
  1. $\langle \text{AcuteHypoxemia}(\text{patient\_alex}) \succeq (0.80, 0.10) \rangle$ *(Pulse oximetry $\text{SpO}_2 = 86\%$ with minor motion artifact.)*
  2. $\langle \text{hasLabMarker}(\text{patient\_alex}, \text{lactate\_reading}) \succeq (0.90, 0.05) \rangle$ *(Arterial blood gas sample verified.)*
  3. $\langle \text{ElevatedLactate}(\text{lactate\_reading}) \succeq (0.75, 0.15) \rangle$ *(Lactate $3.8\;\text{mmol/L}$; slight sample-delay uncertainty.)*

In this setting, a clinician asks:
- *Instance checking:* Does $\mathcal{K}_{\text{ICU}} \models \langle \text{UrgentICUAdmission}(\text{patient\_alex}) \succeq (0.85, 0.10) \rangle$ hold?
- *Tightest entailment:* What are the **best** (tightest) intuitionistic fuzzy bounds on $\text{UrgentICUAdmission}(\text{patient\_alex})$ entailed by $\mathcal{K}_{\text{ICU}}$?

---

## 6.2 Best Intuitionistic Fuzzy Degree Bounds (BIFB)

In crisp $\mathcal{ALC}$, instance checking is a yes/no question. In $\mathcal{IF}$-$\mathcal{ALC}$, clinicians and autonomous agents rarely want to guess a threshold $(\mu, \nu)$ in advance; instead, they want the reasoner to compute the **tightest** lower and upper bounds entailed by the knowledge base across all models.

**Definition 6.2 (Best Intuitionistic Fuzzy Degree Bounds — BIFB).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be a consistent $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base, $C, D$ be concepts, and $a \in N_I$.

1. The **Greatest Lower Bound** ($\text{glb}$) of $C(a)$ with respect to $\mathcal{K}$ is the lattice supremum of all entailed lower-bound degrees:
   $$
\text{glb}(\mathcal{K}, C(a)) = \bigsqcup_{\le_{L^*}} \bigl\{ (\mu, \nu) \in L^* \;\big|\; \mathcal{K} \models \langle C(a) \succeq (\mu, \nu) \rangle \bigr\} = \Bigl(\sup \bigl\{\mu \;\big|\; \mathcal{K} \models \langle C(a) \succeq (\mu, 0) \rangle \bigr\},\; \inf \bigl\{\nu \;\big|\; \mathcal{K} \models \langle C(a) \succeq (0, \nu) \rangle \bigr\}\Bigr).
$$
2. The **Least Upper Bound** ($\text{lub}$) of $C(a)$ with respect to $\mathcal{K}$ is the lattice infimum of all entailed upper-bound degrees:
   $$
\text{lub}(\mathcal{K}, C(a)) = \sqcap_{\le_{L^*}} \bigl\{ (\mu, \nu) \in L^* \;\big|\; \mathcal{K} \models \langle C(a) \preceq (\mu, \nu) \rangle \bigr\} = \Bigl(\inf \bigl\{\mu \;\big|\; \mathcal{K} \models \langle C(a) \preceq (\mu, 0) \rangle \bigr\},\; \sup \bigl\{\nu \;\big|\; \mathcal{K} \models \langle C(a) \preceq (1 - \nu, \nu) \rangle \bigr\}\Bigr).
$$
3. Analogously, the **Greatest Lower Bound for Subsumption** is:
   $$
\text{glb}(\mathcal{K}, C \sqsubseteq D) = \bigsqcup_{\le_{L^*}} \bigl\{ (\mu, \nu) \in L^* \;\big|\; \mathcal{K} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle \bigr\}.
$$

Observe why $\text{glb}(\mathcal{K}, C(a))$ is guaranteed to belong to $L^*$: if $\mu^* = \sup\{\mu \mid \mathcal{K} \models \langle C(a) \succeq (\mu, 0)\rangle\}$ and $\nu^* = \inf\{\nu \mid \mathcal{K} \models \langle C(a) \succeq (0, \nu)\rangle\}$, then in *every* model $\mathcal{I} \models \mathcal{K}$, we have $\mu^* \le \mu_C^{\mathcal{I}}(a^{\mathcal{I}}) \le 1 - \nu_C^{\mathcal{I}}(a^{\mathcal{I}})$. Taking the supremum of $\nu_C^{\mathcal{I}}(a^{\mathcal{I}})$ over all models yields $\mu^* \le 1 - \nu^*$, so $\mu^* + \nu^* \le 1$ and $(\mu^*, \nu^*) \in L^*$. Equivalently:
$$
\text{glb}(\mathcal{K}, C(a)) = \Bigl(\inf_{\mathcal{I} \models \mathcal{K}} \mu_C^{\mathcal{I}}(a^{\mathcal{I}}),\; \sup_{\mathcal{I} \models \mathcal{K}} \nu_C^{\mathcal{I}}(a^{\mathcal{I}})\Bigr), \qquad \text{lub}(\mathcal{K}, C(a)) = \Bigl(\sup_{\mathcal{I} \models \mathcal{K}} \mu_C^{\mathcal{I}}(a^{\mathcal{I}}),\; \inf_{\mathcal{I} \models \mathcal{K}} \nu_C^{\mathcal{I}}(a^{\mathcal{I}})\Bigr).
$$

If $\mathcal{K}$ contains no upper-bound constraints on $C(a)$, then $\text{lub}(\mathcal{K}, C(a)) = (1, 0) = 1_{L^*}$; if $\mathcal{K}$ contains no lower-bound constraints on $C(a)$, then $\text{glb}(\mathcal{K}, C(a)) = (0, 1) = 0_{L^*}$.

---

## 6.3 Reductions to IF-KB Consistency

A fundamental design principle in Description Logic reasoning is to reduce all reasoning services to a single core procedure: **IF-KB consistency**.

**Proposition 6.1 (Reductions to IF-KB Consistency).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be an $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base over $(T^*, S^*, N^*_s, I^*)$ where $I^*(A, B) = S^*(N^*_s(A), B)$ (which holds for both Zadeh logic and Łukasiewicz logic). Let $a \in N_I$ be an individual name and $b \in N_I$ be a fresh individual name not appearing in $\mathcal{K}$.

1. **IF-Concept Satisfiability:** $C$ is $L^*$-satisfiable to degree $(\mu, \nu)$ w.r.t. $\mathcal{K}$ if and only if $\mathcal{K} \cup \{\langle C(b) \succeq (\mu, \nu) \rangle\}$ is consistent.
2. **IF-Instance Checking:**
   - $\mathcal{K} \models \langle C(a) \succeq (\mu, \nu) \rangle$ if and only if $\mathcal{K} \models \langle C(a) \succeq (\mu, 0) \rangle$ and $\mathcal{K} \models \langle C(a) \succeq (0, \nu) \rangle$. Equivalently, neither $\mathcal{K} \cup \{\mu_C(a) < \mu\}$ nor $\mathcal{K} \cup \{\nu_C(a) > \nu\}$ is consistent.
   - $\mathcal{K} \models \langle C(a) \preceq (\mu, \nu) \rangle$ if and only if neither $\mathcal{K} \cup \{\mu_C(a) > \mu\}$ nor $\mathcal{K} \cup \{\nu_C(a) < \nu\}$ is consistent.
3. **IF-Subsumption:** $\mathcal{K} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$ if and only if neither $\mathcal{K} \cup \{\mu_{\neg C \sqcup D}(b) < \mu\}$ nor $\mathcal{K} \cup \{\nu_{\neg C \sqcup D}(b) > \nu\}$ is consistent.
4. **BIFB via Binary Search / Optimization:** For any rational precision $\varepsilon > 0$, $\text{glb}(\mathcal{K}, C(a)) = (\mu^*, \nu^*)$ and $\text{lub}(\mathcal{K}, C(a))$ can be approximated to within $\varepsilon$ using $O(\log(1/\varepsilon))$ IF-KB consistency checks via binary search over $[0, 1]$ for each component, or computed *exactly* in a single pass by optimizing $\mu_C(a)$ and $\nu_C(a)$ subject to the consistency constraints of $\mathcal{K}$.

*Proof.*
1. ($\Rightarrow$) If $C$ is $(\mu, \nu)$-satisfiable w.r.t. $\mathcal{K}$, there is a model $\mathcal{I} \models \mathcal{K}$ and $x \in \Delta^{\mathcal{I}}$ with $C^{\mathcal{I}}(x) \ge_{L^*} (\mu, \nu)$. Extending $\mathcal{I}$ by setting $b^{\mathcal{I}} = x$ yields a model of $\mathcal{K} \cup \{\langle C(b) \succeq (\mu, \nu) \rangle\}$. ($\Leftarrow$) Any model $\mathcal{I}$ of $\mathcal{K} \cup \{\langle C(b) \succeq (\mu, \nu) \rangle\}$ is a model of $\mathcal{K}$ with $x = b^{\mathcal{I}} \in \Delta^{\mathcal{I}}$ witnessing $C^{\mathcal{I}}(x) \ge_{L^*} (\mu, \nu)$.
2. By definition of $\le_{L^*}$, $C^{\mathcal{I}}(a^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$ holds iff $\mu_C^{\mathcal{I}}(a^{\mathcal{I}}) \ge \mu$ and $\nu_C^{\mathcal{I}}(a^{\mathcal{I}}) \le \nu$. Notice that because $\le_{L^*}$ is a *partial* order, the negation of $C^{\mathcal{I}}(a^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$ is the disjunction $(\mu_C^{\mathcal{I}}(a^{\mathcal{I}}) < \mu) \lor (\nu_C^{\mathcal{I}}(a^{\mathcal{I}}) > \nu)$, rather than $C^{\mathcal{I}}(a^{\mathcal{I}}) \le_{L^*} (\mu, \nu)$. Hence $\mathcal{K} \models \langle C(a) \succeq (\mu, \nu) \rangle$ holds iff no model of $\mathcal{K}$ satisfies $\mu_C^{\mathcal{I}}(a^{\mathcal{I}}) < \mu$ and no model of $\mathcal{K}$ satisfies $\nu_C^{\mathcal{I}}(a^{\mathcal{I}}) > \nu$. The $\preceq$ case is dual.
3. Since $I^*(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x)) = S^*(N^*_s(C^{\mathcal{I}}(x)), D^{\mathcal{I}}(x)) = (\neg C \sqcup D)^{\mathcal{I}}(x)$, we have $\mathcal{K} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$ iff $(\neg C \sqcup D)^{\mathcal{I}}(x) \ge_{L^*} (\mu, \nu)$ for all models $\mathcal{I} \models \mathcal{K}$ and all $x \in \Delta^{\mathcal{I}}$. Since $b$ is fresh, a counterexample element $x \in \Delta^{\mathcal{I}}$ exists iff either $\mathcal{K} \cup \{\mu_{\neg C \sqcup D}(b) < \mu\}$ or $\mathcal{K} \cup \{\nu_{\neg C \sqcup D}(b) > \nu\}$ is consistent.
4. Both $\mathcal{K} \models \langle C(a) \succeq (\mu, 0) \rangle$ and $\mathcal{K} \models \langle C(a) \succeq (0, \nu) \rangle$ are monotonic in $\mu$ and $\nu$ respectively (if $\mathcal{K} \models \langle C(a) \succeq (\mu_2, 0) \rangle$ and $\mu_1 \le \mu_2$, then $\mathcal{K} \models \langle C(a) \succeq (\mu_1, 0) \rangle$). Thus binary search over $[0, 1]$ locates $\mu^*$ and $\nu^*$ to tolerance $\varepsilon$ in $\lceil \log_2(1/\varepsilon) \rceil$ consistency tests. Alternatively, minimizing $\mu_C(a)$ and maximizing $\nu_C(a)$ over the feasible region of $\mathcal{K}$ yields $(\mu^*, \nu^*)$ directly. $\blacksquare$

> **Algorithmic Insight:** Because $\le_{L^*}$ is a partial order, negating $\langle C(a) \succeq (\mu, \nu) \rangle$ splits into two independent scalar checks ($\mu_C(a) < \mu$ and $\nu_C(a) > \nu$). In Section 6.6, we will see that encoding the tableau constraint system as a Mixed-Integer Linear Program (MILP) computes exact BIFB bounds directly via linear objective functions, avoiding binary search altogether.

```mermaid
flowchart LR
    KB["IF-KB K = (T, A)<br/>+ Query C(a)"] --> NNF["1. NNF Transformation<br/>(Push ¬ inward)"]
    NNF --> TAB["2. IF-Tableau Rules<br/>+ Blocking Conditions"]
    TAB --> CLASH{"3. Clash<br/>Detected?"}
    CLASH -- "All branches clash" --> INCON["Inconsistent KB"]
    CLASH -- "Clash-free & complete" --> MILP["4. MILP Encoding<br/>of Constraint System C"]
    MILP --> OPT["5. Solve MILP<br/>min μ_C(a), max ν_C(a)"]
    OPT --> BIFB["BIFB Result:<br/>glb(K, C(a)) & lub(K, C(a))"]
```

---

## 6.4 A Tableau Calculus for $\mathcal{IF}$-$\mathcal{ALC}$

To decide IF-KB consistency, we generalize the classical $\mathcal{ALC}$ tableau algorithm. First, we standardize concept expressions by pushing negations inward.

### 6.4.1 Negation Normal Form (NNF)

**Definition 6.3 (Negation Normal Form for $\mathcal{IF}$-$\mathcal{ALC}$).**
An $\mathcal{IF}$-$\mathcal{ALC}$ concept is in **Negation Normal Form (NNF)** if the negation operator $\neg$ appears only directly in front of atomic concept names $A \in N_C$. Under standard negation $N^*_s(\mu, \nu) = (\nu, \mu)$ and dual $(T^*, S^*)$ satisfying De Morgan and quantifier duality laws (Theorem 4.1), the NNF transformation $\text{nnf}(\cdot)$ is defined recursively as:
$$
\begin{aligned}
\text{nnf}(A) &= A, & \text{nnf}(\neg A) &= \neg A \quad (A \in N_C), \\
\text{nnf}(\top) &= \top, & \text{nnf}(\neg \top) &= \bot, \\
\text{nnf}(\bot) &= \bot, & \text{nnf}(\neg \bot) &= \top, \\
\text{nnf}(\neg \neg C) &= \text{nnf}(C), \\
\text{nnf}(C \sqcap D) &= \text{nnf}(C) \sqcap \text{nnf}(D), & \text{nnf}(\neg(C \sqcap D)) &= \text{nnf}(\neg C) \sqcup \text{nnf}(\neg D), \\
\text{nnf}(C \sqcup D) &= \text{nnf}(C) \sqcup \text{nnf}(D), & \text{nnf}(\neg(C \sqcup D)) &= \text{nnf}(\neg C) \sqcap \text{nnf}(\neg D), \\
\text{nnf}(\exists R.C) &= \exists R.\text{nnf}(C), & \text{nnf}(\neg \exists R.C) &= \forall R.\text{nnf}(\neg C), \\
\text{nnf}(\forall R.C) &= \forall R.\text{nnf}(C), & \text{nnf}(\neg \forall R.C) &= \exists R.\text{nnf}(\neg C).
\end{aligned}
$$
Every IF-GCI $\langle C \sqsubseteq D, (\mu, \nu) \rangle \in \mathcal{T}$ is rewritten into its NNF disjunctive form $\langle \text{nnf}(\neg C) \sqcup \text{nnf}(D), (\mu, \nu) \rangle$, and every IF-equivalence $\langle C \equiv D, (\mu, \nu) \rangle$ is replaced by the two IF-GCIs $\langle C \sqsubseteq D, (\mu, \nu) \rangle$ and $\langle D \sqsubseteq C, (\mu, \nu) \rangle$.

By Theorem 4.1, $\text{nnf}(C)^{\mathcal{I}}(x) = C^{\mathcal{I}}(x)$ for every IF-interpretation $\mathcal{I}$ and $x \in \Delta^{\mathcal{I}}$ under both Zadeh and Łukasiewicz semantics. Moreover, $\text{nnf}(C)$ is computable in linear time $O(|C|)$.

Let $\text{sub}(\mathcal{K})$ denote the set of all subconcepts (in NNF) appearing in $\mathcal{T} \cup \mathcal{A}$, including $\text{nnf}(\neg C) \sqcup \text{nnf}(D)$ for each IF-GCI $\langle C \sqsubseteq D, (\mu, \nu) \rangle \in \mathcal{T}$.

#### Worked Example 6.2: NNF Transformation of $\mathcal{K}_{\text{ICU}}$

In $\mathcal{K}_{\text{ICU}}$ (Example 6.1):
1. GCI 1: $\langle \text{AcuteHypoxemia} \sqcap \exists \text{hasLabMarker}.\text{ElevatedLactate} \sqsubseteq \text{OrganDysfunction},\; (0.85, 0.05) \rangle$ transforms to:
   $$
G_1 = \text{nnf}\bigl(\neg(\text{AcuteHypoxemia} \sqcap \exists \text{hasLabMarker}.\text{ElevatedLactate})\bigr) \sqcup \text{OrganDysfunction}
$$
   $$
= \bigl(\neg\text{AcuteHypoxemia} \sqcup \forall \text{hasLabMarker}.\neg\text{ElevatedLactate}\bigr) \sqcup \text{OrganDysfunction},
$$
   constrained at every individual $v$ by $G_1(v) \succeq (0.85, 0.05)$.
2. GCI 2: $\langle \text{OrganDysfunction} \sqsubseteq \text{UrgentICUAdmission},\; (0.90, 0.05) \rangle$ transforms to:
   $$
G_2 = \neg\text{OrganDysfunction} \sqcup \text{UrgentICUAdmission},
$$
   constrained at every individual $v$ by $G_2(v) \succeq (0.90, 0.05)$.

---

### 6.4.2 IF-Completion Forest and Constraint System

Unlike crisp $\mathcal{ALC}$ where a node label simply records which concepts an individual belongs to, an $\mathcal{IF}$-$\mathcal{ALC}$ tableau must track **graded membership and non-membership degrees** as symbolic variables coupled by algebraic constraints.

**Definition 6.4 (IF-Completion Forest / Constraint System).**
An **IF-completion forest** (or **constraint system**) for an NNF-normalized knowledge base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ is a tuple $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$, where:
1. $V$ is a finite set of **nodes** partitioned into **root nodes** (one for each named individual $a \in N_I(\mathcal{A})$) and **generated nodes** (fresh individuals created during expansion).
2. $E \subseteq V \times V$ is a set of directed **edges** representing role links.
3. $\mathcal{L}$ is a **labeling function** mapping:
   - Each node $v \in V$ to a set $\mathcal{L}(v) \subseteq \text{sub}(\mathcal{K})$ of NNF concepts.
   - Each edge $(u, v) \in E$ to a role name $\mathcal{L}(u, v) \in N_R$.
4. $\mathcal{C}$ is a finite set of **symbolic constraints** over real-valued variables:
   - For each node $v \in V$ and concept $C \in \mathcal{L}(v)$, a pair of variables $x_{v, C} = (x_{v, C}^\mu, x_{v, C}^\nu)$,
   - For each edge $(u, v) \in E$ with $\mathcal{L}(u, v) = R$, a pair of variables $x_{(u, v), R} = (x_{(u, v), R}^\mu, x_{(u, v), R}^\nu)$,
   subject to the **lattice validity constraints** for every variable pair $(x^\mu, x^\nu)$:
   $$
x^\mu \ge 0, \qquad x^\nu \ge 0, \qquad x^\mu + x^\nu \le 1.
$$

**Initialization:** Given $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ in NNF, the initial completion forest $\mathcal{F}_0 = (V_0, E_0, \mathcal{L}_0, \mathcal{C}_0)$ is constructed as follows:
- $V_0 = \{v_a \mid a \in N_I(\mathcal{A})\}$.
- For each $\langle C(a) \succeq (\mu, \nu) \rangle \in \mathcal{A}$: add $C$ to $\mathcal{L}_0(v_a)$ and add $x_{v_a, C}^\mu \ge \mu,\; x_{v_a, C}^\nu \le \nu$ to $\mathcal{C}_0$.
- For each $\langle C(a) \preceq (\mu, \nu) \rangle \in \mathcal{A}$: add $C$ to $\mathcal{L}_0(v_a)$ and add $x_{v_a, C}^\mu \le \mu,\; x_{v_a, C}^\nu \ge \nu$ to $\mathcal{C}_0$.
- For each $\langle R(a, b) \succeq (\mu, \nu) \rangle \in \mathcal{A}$: add $(v_a, v_b)$ to $E_0$ with $\mathcal{L}_0(v_a, v_b) = R$, and add $x_{(v_a, v_b), R}^\mu \ge \mu,\; x_{(v_a, v_b), R}^\nu \le \nu$ to $\mathcal{C}_0$ (and similarly for $\preceq$).
- For every $v \in V_0$ and atomic negation $\neg A \in \mathcal{L}_0(v)$, enforce $x_{v, \neg A}^\mu = x_{v, A}^\nu$ and $x_{v, \neg A}^\nu = x_{v, A}^\mu$ (adding $A$ to $\mathcal{L}_0(v)$ if needed). For $\top$ and $\bot$, enforce $x_{v, \top} = (1, 0)$ and $x_{v, \bot} = (0, 1)$.

---

### 6.4.3 Tableau Expansion Rules

We now define the expansion rules that transform $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ by decomposing complex concepts and propagating TBox axioms. To unify Zadeh and Łukasiewicz semantics cleanly, we write $x_1 = T^*(x_2, x_3)$ and $x_1 = S^*(x_2, x_3)$ to denote the corresponding componentwise equations:
- **Under Zadeh semantics** $(T^*_{\min}, S^*_{\max}, N^*_s, I^*_{KD})$:
  $$
\begin{aligned}
  x_1 = T^*_{\min}(x_2, x_3) &\iff x_1^\mu = \min(x_2^\mu, x_3^\mu),\quad x_1^\nu = \max(x_2^\nu, x_3^\nu), \\
  x_1 = S^*_{\max}(x_2, x_3) &\iff x_1^\mu = \max(x_2^\mu, x_3^\mu),\quad x_1^\nu = \min(x_2^\nu, x_3^\nu), \\
  x_1 = I^*_{KD}(x_2, x_3) &\iff x_1^\mu = \max(x_2^\nu, x_3^\mu),\quad x_1^\nu = \min(x_2^\mu, x_3^\nu).
  \end{aligned}
$$
- **Under Łukasiewicz semantics** $(T^*_{L}, S^*_{L}, N^*_s, I^*_{L})$:
  $$
\begin{aligned}
  x_1 = T^*_{L}(x_2, x_3) &\iff x_1^\mu = \max(0,\, x_2^\mu + x_3^\mu - 1),\quad x_1^\nu = \min(1,\, x_2^\nu + x_3^\nu), \\
  x_1 = S^*_{L}(x_2, x_3) &\iff x_1^\mu = \min(1,\, x_2^\mu + x_3^\mu),\quad x_1^\nu = \max(0,\, x_2^\nu + x_3^\nu - 1), \\
  x_1 = I^*_{L}(x_2, x_3) &\iff x_1^\mu = \min(1,\, x_2^\nu + x_3^\mu),\quad x_1^\nu = \max(0,\, x_2^\mu + x_3^\nu - 1).
  \end{aligned}
$$

**Definition 6.5 (Tableau Expansion Rules for $\mathcal{IF}$-$\mathcal{ALC}$).**
Let $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ be an IF-completion forest. A node $v \in V$ is **indirectly blocked** if any of its ancestors is blocked (Definition 6.6 below); otherwise it is **active** (or **unblocked**). The expansion rules are:

1. **$\sqcap$-rule:** If $C \sqcap D \in \mathcal{L}(v)$, $v$ is not blocked, and the rule has not yet been applied to $(v, C \sqcap D)$, then:
   - Add $C$ and $D$ to $\mathcal{L}(v)$, and
   - Add $x_{v, C \sqcap D} = T^*(x_{v, C}, x_{v, D})$ to $\mathcal{C}$.

2. **$\sqcup$-rule:** If $C \sqcup D \in \mathcal{L}(v)$, $v$ is not blocked, and the rule has not yet been applied to $(v, C \sqcup D)$, then:
   - Add $C$ and $D$ to $\mathcal{L}(v)$, and
   - Add $x_{v, C \sqcup D} = S^*(x_{v, C}, x_{v, D})$ to $\mathcal{C}$.

3. **$\exists$-rule:** If $\exists R.C \in \mathcal{L}(v)$, $v$ is not blocked, and the $\exists$-rule has not yet been applied to $(v, \exists R.C)$, then:
   - **Witness generation:** Create a fresh generated node $w \notin V$ with $\mathcal{L}(w) = \{C\}$, add edge $(v, w)$ to $E$ with $\mathcal{L}(v, w) = R$, and add to $\mathcal{C}$:
     $$
x_{v, \exists R.C} = T^*\bigl(x_{(v, w), R},\, x_{w, C}\bigr).
$$
   - **Supremum consistency across existing $R$-neighbors:** For every other $R$-successor $u$ of $v$ (i.e., $(v, u) \in E$ with $\mathcal{L}(v, u) = R$), add $C$ to $\mathcal{L}(u)$ and add $T^*(x_{(v, u), R}, x_{u, C}) \le_{L^*} x_{v, \exists R.C}$ to $\mathcal{C}$.

4. **$\forall$-rule:** If $\forall R.C \in \mathcal{L}(v)$, $v$ is not blocked, and there exists an $R$-successor $u$ of $v$ (i.e., $(v, u) \in E$ with $\mathcal{L}(v, u) = R$) such that $I^*(x_{(v, u), R}, x_{u, C}) \ge_{L^*} x_{v, \forall R.C}$ is not yet in $\mathcal{C}$, then:
   - Add $C$ to $\mathcal{L}(u)$, and
   - Add $x_{v, \forall R.C} \le_{L^*} I^*(x_{(v, u), R}, x_{u, C})$ to $\mathcal{C}$.
   - *(If $x_{v, \forall R.C}$ has a non-trivial upper bound $\preceq$, nondeterministically select an $R$-successor $u$—or create a fresh witness $w$ if none exists—and enforce equality $x_{v, \forall R.C} = I^*(x_{(v, w), R}, x_{w, C})$.)*

5. **$\sqsubseteq$-rule (TBox rule):** If $\langle C \sqsubseteq D, (\mu, \nu) \rangle \in \mathcal{T}$ (rewritten in NNF as $G = \text{nnf}(\neg C) \sqcup \text{nnf}(D)$), $v \in V$ is not blocked, and $G \notin \mathcal{L}(v)$, then:
   - Add $G$ to $\mathcal{L}(v)$, and
   - Add $x_{v, G}^\mu \ge \mu$ and $x_{v, G}^\nu \le \nu$ to $\mathcal{C}$.

6. **$\neg$-rule (Atomic Negation):** If $\neg A \in \mathcal{L}(v)$ for $A \in N_C$ and $A \notin \mathcal{L}(v)$, add $A$ to $\mathcal{L}(v)$ and add $x_{v, \neg A}^\mu = x_{v, A}^\nu,\; x_{v, \neg A}^\nu = x_{v, A}^\mu$ to $\mathcal{C}$.

Notice a crucial difference from crisp $\mathcal{ALC}$: in $\mathcal{IF}$-$\mathcal{ALC}$, the $\sqcup$-rule does **not** branch into two separate tableau trees! Instead, it keeps a single completion forest and records the $S^*$ equation in $\mathcal{C}$, delegating disjunctive choices to the constraint solver (Section 6.6). (Nondeterministic branching only arises if the $\forall$-rule must select a witness for an upper-bound $\preceq$ assertion.)

---

### Worked Example 6.3: Tracing the Tableau on `patient_alex`

Let us apply the initialization and expansion rules of Definition 6.5 to $\mathcal{K}_{\text{ICU}}$ (Examples 6.1 and 6.2).

1. **Initialization ($\mathcal{F}_0$):**
   - Root nodes: $v_a$ (`patient_alex`), $v_l$ (`lactate_reading`).
   - Edge: $(v_a, v_l)$ with label `hasLabMarker`, and $x_{(v_a, v_l), \text{hasLabMarker}}^\mu \ge 0.90,\; x_{(v_a, v_l), \text{hasLabMarker}}^\nu \le 0.05$.
   - Labels & ABox constraints:
     - $\text{AcuteHypoxemia} \in \mathcal{L}(v_a)$ with $x_{v_a, \text{AH}}^\mu \ge 0.80,\; x_{v_a, \text{AH}}^\nu \le 0.10$.
     - $\text{ElevatedLactate} \in \mathcal{L}(v_l)$ with $x_{v_l, \text{EL}}^\mu \ge 0.75,\; x_{v_l, \text{EL}}^\nu \le 0.15$.

2. **Applying the $\sqsubseteq$-rule at $v_a$:**
   - Add $G_1 = (\neg\text{AH} \sqcup \forall\text{hasLabMarker}.\neg\text{EL}) \sqcup \text{OD}$ to $\mathcal{L}(v_a)$ with $x_{v_a, G_1}^\mu \ge 0.85,\; x_{v_a, G_1}^\nu \le 0.05$.
   - Add $G_2 = \neg\text{OD} \sqcup \text{UIA}$ to $\mathcal{L}(v_a)$ with $x_{v_a, G_2}^\mu \ge 0.90,\; x_{v_a, G_2}^\nu \le 0.05$.
   *(Here $\text{AH}=\text{AcuteHypoxemia}$, $\text{EL}=\text{ElevatedLactate}$, $\text{OD}=\text{OrganDysfunction}$, $\text{UIA}=\text{UrgentICUAdmission}$.)*

3. **Applying the $\sqcup$-rule, $\neg$-rule, and $\forall$-rule at $v_a$:**
   - Expanding $G_1$ adds $\neg\text{AH} \sqcup \forall\text{hasLabMarker}.\neg\text{EL}$ and $\text{OD}$ to $\mathcal{L}(v_a)$, then adds $\neg\text{AH}$ and $\forall\text{hasLabMarker}.\neg\text{EL}$ to $\mathcal{L}(v_a)$.
   - The $\neg$-rule sets $x_{v_a, \neg\text{AH}}^\mu = x_{v_a, \text{AH}}^\nu \le 0.10$ and $x_{v_a, \neg\text{AH}}^\nu = x_{v_a, \text{AH}}^\mu \ge 0.80$.
   - The $\forall$-rule applies to $\forall\text{hasLabMarker}.\neg\text{EL} \in \mathcal{L}(v_a)$ along edge $(v_a, v_l)$, adding $\neg\text{EL}$ to $\mathcal{L}(v_l)$ and the constraint:
     $$
x_{v_a, \forall\text{hasLabMarker}.\neg\text{EL}} \le_{L^*} I^*\bigl(x_{(v_a, v_l), \text{hasLabMarker}},\; x_{v_l, \neg\text{EL}}\bigr),
$$
     where $x_{v_l, \neg\text{EL}}^\mu = x_{v_l, \text{EL}}^\nu \le 0.15$ and $x_{v_l, \neg\text{EL}}^\nu = x_{v_l, \text{EL}}^\mu \ge 0.75$.
   - Expanding $G_2$ adds $\neg\text{OD}$ and $\text{UIA}$ to $\mathcal{L}(v_a)$, with $x_{v_a, \neg\text{OD}}^\mu = x_{v_a, \text{OD}}^\nu$ and $x_{v_a, \neg\text{OD}}^\nu = x_{v_a, \text{OD}}^\mu$.

4. **Applying the $\sqsubseteq$-rule at $v_l$:**
   - $G_1$ and $G_2$ are also added to $\mathcal{L}(v_l)$ (since $\mathcal{T}_{\text{ICU}}$ holds globally). Because $v_l$ has no `hasLabMarker` successors, $\forall\text{hasLabMarker}.\neg\text{EL}$ at $v_l$ is vacuously satisfied with $(1, 0)$ (so $\neg\text{EL}$ need not be refuted at $v_l$, and $G_1, G_2$ at $v_l$ are satisfied by setting $\text{OD}(v_l) = (0, 1)$, $\text{UIA}(v_l) = (0, 1)$, or $\text{AH}(v_l) = (0, 1)$).

The resulting completion forest for `patient_alex` is shown below:

```mermaid
graph TD
    VA["<b>v_a (patient_alex)</b><br/>AH: μ ≥ 0.80, ν ≤ 0.10<br/>G1 = (¬AH ⊔ ∀hasLabMarker.¬EL) ⊔ OD: μ ≥ 0.85, ν ≤ 0.05<br/>G2 = ¬OD ⊔ UIA: μ ≥ 0.90, ν ≤ 0.05<br/>OD, ¬OD, UIA"]
    VL["<b>v_l (lactate_reading)</b><br/>EL: μ ≥ 0.75, ν ≤ 0.15<br/>¬EL: μ = ν_EL ≤ 0.15, ν = μ_EL ≥ 0.75<br/>G1, G2 (vacuously satisfied)"]

    VA -->|"hasLabMarker<br/>μ ≥ 0.90, ν ≤ 0.05"| VL
```

---

## 6.5 Clash Conditions, Blocking, and Metatheory

With general TBoxes (cyclic IF-GCIs such as $\langle A \sqsubseteq \exists R.A, (0.8, 0.1) \rangle$), the $\exists$-rule and $\sqsubseteq$-rule could generate an infinite chain of nodes $v_0 \to v_1 \to v_2 \to \cdots$ unless we impose a **blocking condition**. We also must specify when a completion forest fails (**clashes**).

**Definition 6.6 (Clash and Blocking Conditions).**
Let $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ be an IF-completion forest.

1. **Clash Conditions:** $\mathcal{F}$ contains a **clash** if the constraint system $\mathcal{C}$ is **infeasible** over $\mathbb{R}_{\ge 0}$; that is, there is no variable assignment satisfying all constraints in $\mathcal{C}$. Typical concrete clashes include:
   - **Lattice violation:** $\mathcal{C}$ forces $x^\mu + x^\nu > 1$, or $x^\mu < 0$, or $x^\nu < 0$ for some variable pair $(x^\mu, x^\nu)$.
   - **Bound contradiction:** $\mathcal{C}$ forces $x^\mu \ge l$ and $x^\mu \le u$ with $l > u$ (or similarly for $x^\nu$).
   - **Top/Bottom contradiction:** $\mathcal{C}$ forces $x_{v, \bot}^\mu > 0$ or $x_{v, \bot}^\nu < 1$, or $x_{v, \top}^\mu < 1$ or $x_{v, \top}^\nu > 0$.
   - **Negation contradiction:** $\mathcal{C}$ forces $x_{v, \neg A}^\mu \ne x_{v, A}^\nu$ or $x_{v, \neg A}^\nu \ne x_{v, A}^\mu$.

2. **Blocking Condition (Subset Blocking):** A generated (non-root) node $v \in V$ is **directly blocked** by an ancestor $u \in V$ if:
   $$
\mathcal{L}(v) \subseteq \mathcal{L}(u).
$$
   A node $v$ is **blocked** if it is directly blocked or if its parent (or any ancestor) is blocked (i.e., **indirectly blocked**). No expansion rules are applied to blocked nodes.

3. **Complete Forest:** $\mathcal{F}$ is **complete** if no expansion rule in Definition 6.5 is applicable to any unblocked node in $\mathcal{F}$.

**Theorem 6.1 (Termination, Soundness, and Completeness of the $\mathcal{IF}$-$\mathcal{ALC}$ Tableau).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be an $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base over Zadeh or Łukasiewicz semantics.
1. **Termination:** Every sequence of rule applications starting from $\mathcal{F}_0$ terminates in a finite number of steps.
2. **Soundness:** If the tableau algorithm produces a complete, clash-free IF-completion forest $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$, then $\mathcal{K}$ is consistent.
3. **Completeness:** If $\mathcal{K}$ is consistent, then the tableau algorithm can produce a complete, clash-free IF-completion forest $\mathcal{F}$.

*Proof Sketch.*
1. **Termination:** Let $m = |\text{sub}(\mathcal{K})|$ be the number of NNF subconcepts of $\mathcal{K}$. Every node label $\mathcal{L}(v)$ is a subset of $\text{sub}(\mathcal{K})$, so there are at most $2^m$ distinct node labels. Along any root-to-leaf path of generated nodes, if a path has length greater than $2^m$, by the Pigeonhole Principle two generated nodes $u, v$ on the path must have $\mathcal{L}(u) = \mathcal{L}(v)$ (hence $\mathcal{L}(v) \subseteq \mathcal{L}(u)$), so $v$ is blocked and cannot generate further descendants. Moreover, each unblocked node $v$ can trigger the $\exists$-rule at most once per $\exists R.C \in \text{sub}(\mathcal{K})$ and the $\forall$-witness rule at most once per $\forall R.C \in \text{sub}(\mathcal{K})$ (at most $m$ successors in total). Thus the forest has bounded out-degree $m$ and bounded depth $2^m$, guaranteeing termination.
2. **Soundness:** Suppose $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ is complete and clash-free. Since $\mathcal{F}$ is clash-free, $\mathcal{C}$ admits a feasible solution $\theta$ assigning values $\theta(x) = (\theta(x^\mu), \theta(x^\nu)) \in L^*$ to all variables. We construct an IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ by **unraveling** blocked nodes:
   - Let $\Delta^{\mathcal{I}}$ consist of all unblocked nodes in $V$ together with infinite paths obtained by replacing each blocked node $v$ (blocked by ancestor $u$) with a copy of the sub-tree rooted at $u$ (standard DL unraveling).
   - For each named individual $a \in N_I(\mathcal{A})$, set $a^{\mathcal{I}} = v_a$.
   - For each atomic concept $A \in N_C$ and node $v$ (or copy of $u$), set $A^{\mathcal{I}}(v) = \theta(x_{v, A})$ if $A \in \mathcal{L}(v)$ and $(0, 1)$ otherwise.
   - For each atomic role $R \in N_R$, set $R^{\mathcal{I}}(v, w) = \theta(x_{(v, w), R})$ if $(v, w) \in E$ with $\mathcal{L}(v, w) = R$ (or via the unraveled edge from $u$ to its $R$-successors), and $(0, 1)$ otherwise.
   By structural induction on NNF concepts $C \in \mathcal{L}(v)$, because $\theta$ satisfies all $T^*, S^*, I^*$ equations and inequalities in $\mathcal{C}$, one shows $C^{\mathcal{I}}(v) = \theta(x_{v, C})$ (or $\ge_{L^*} / \le_{L^*}$ as required by the ABox/TBox constraints). Since every unblocked node has all TBox formulas $G \in \mathcal{L}(v)$ with $\theta(x_{v, G}) \ge_{L^*} (\mu, \nu)$, and blocked nodes inherit the evaluation of their blocking ancestor $u$, $\mathcal{I}$ satisfies every axiom in $\mathcal{T} \cup \mathcal{A}$. Hence $\mathcal{I} \models \mathcal{K}$.
3. **Completeness:** Suppose $\mathcal{K}$ is consistent. Under Zadeh and Łukasiewicz semantics, $\mathcal{IF}$-$\mathcal{ALC}$ enjoys the **witnessed-model property**, so $\mathcal{K}$ admits a witnessed model $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ in which every supremum for $\exists R.C$ and infimum for $\forall R.C$ is attained at some element of $\Delta^{\mathcal{I}}$. We construct a mapping $\pi : V \to \Delta^{\mathcal{I}}$ alongside the tableau expansion, starting with $\pi(v_a) = a^{\mathcal{I}}$ for all $a \in N_I(\mathcal{A})$. Whenever the $\exists$-rule creates a witness $w$ for $\exists R.C \in \mathcal{L}(v)$, we choose $\pi(w) \in \Delta^{\mathcal{I}}$ to be a domain element attaining $(\exists R.C)^{\mathcal{I}}(\pi(v)) = T^*(R^{\mathcal{I}}(\pi(v), \pi(w)), C^{\mathcal{I}}(\pi(w)))$ (and similarly for $\forall$-witnesses when an upper bound $\preceq$ requires selecting an infimum-attaining $R$-successor). Setting $\theta(x_{v, C}) = C^{\mathcal{I}}(\pi(v))$ and $\theta(x_{(v,w), R}) = R^{\mathcal{I}}(\pi(v), \pi(w))$ satisfies every constraint added to $\mathcal{C}$, so $\mathcal{C}$ remains feasible and no clash can occur. $\blacksquare$

---

## 6.6 Reduction of the Constraint System $\mathcal{C}$ to a Mixed-Integer Linear Program (MILP)

To actually *solve* the constraint system $\mathcal{C}$—and to compute exact BIFB bounds—we translate $\mathcal{C}$ into a **Mixed-Integer Linear Program (MILP)**, which can be solved by standard off-the-shelf optimizers (e.g., Gurobi, CPLEX, HiGHS, or CBC).

Every variable $x \in [0, 1]$ is continuous, and we introduce binary indicator variables $\delta \in \{0, 1\}$ to linearize the piecewise-linear $\min$ and $\max$ operators. Because all membership and non-membership variables lie in $[0, 1]$, the big-$M$ constant is simply $M = 1$ (which keeps the LP relaxation tight and numerically stable).

### 6.6.1 Exact MILP Encodings

1. **Lattice Validity & Atomic Negation (Linear):**
   For every variable pair $(x^\mu, x^\nu)$:
   $$
0 \le x^\mu \le 1, \qquad 0 \le x^\nu \le 1, \qquad x^\mu + x^\nu \le 1.
$$
   For atomic negation $\neg A$: $x_{v, \neg A}^\mu = x_{v, A}^\nu$ and $x_{v, \neg A}^\nu = x_{v, A}^\mu$.

2. **Zadeh Semantics ($T^*_{\min}, S^*_{\max}, I^*_{KD}$):**
   - **Minimum $z = \min(a, b)$** with binary variable $\delta \in \{0, 1\}$:
     $$
z \le a, \qquad z \le b, \qquad z \ge a - (1 - \delta), \qquad z \ge b - \delta.
$$
     *(If $\delta = 1$, $z = a \le b$; if $\delta = 0$, $z = b \le a$.)*
   - **Maximum $z = \max(a, b)$** with binary variable $\delta \in \{0, 1\}$:
     $$
z \ge a, \qquad z \ge b, \qquad z \le a + (1 - \delta), \qquad z \le b + \delta.
$$
     *(If $\delta = 1$, $z = a \ge b$; if $\delta = 0$, $z = b \ge a$.)*
   - These two gadgets immediately encode $T^*_{\min}$ ($z^\mu = \min(a^\mu, b^\mu),\; z^\nu = \max(a^\nu, b^\nu)$), $S^*_{\max}$ ($z^\mu = \max(a^\mu, b^\mu),\; z^\nu = \min(a^\nu, b^\nu)$), and $I^*_{KD}$ ($z^\mu = \max(a^\nu, b^\mu),\; z^\nu = \min(a^\mu, b^\nu)$).

3. **Łukasiewicz Semantics ($T^*_{L}, S^*_{L}, I^*_{L}$):**
   - **Bounded product $z = \max(0, a + b - 1)$** with binary variable $\delta \in \{0, 1\}$:
     $$
z \ge 0, \qquad z \ge a + b - 1, \qquad z \le \delta, \qquad z \le a + b - 1 + (1 - \delta).
$$
     *(If $\delta = 0$, $z = 0 \ge a+b-1$; if $\delta = 1$, $z = a+b-1 \ge 0$.)*
   - **Bounded sum $z = \min(1, a + b)$** with binary variable $\delta \in \{0, 1\}$:
     $$
z \le 1, \qquad z \le a + b, \qquad z \ge 1 - \delta, \qquad z \ge a + b - (1 - \delta).
$$
     *(If $\delta = 0$, $z = 1 \le a+b$; if $\delta = 1$, $z = a+b \le 1$.)*
   - These two gadgets encode $T^*_{L}$, $S^*_{L}$, and $I^*_{L}$ exactly.

4. **Computing BIFB via MILP Objectives:**
   Given a clash-free, complete forest $\mathcal{F}$ with MILP constraint set $\mathcal{M}(\mathcal{C})$:
   - $\text{glb}(\mathcal{K}, C(a)) = (\mu^*, \nu^*)$ where $\mu^* = \min \{x_{v_a, C}^\mu \mid \mathcal{M}(\mathcal{C})\}$ and $\nu^* = \max \{x_{v_a, C}^\nu \mid \mathcal{M}(\mathcal{C})\}$.
   - $\text{lub}(\mathcal{K}, C(a)) = (\overline{\mu}, \overline{\nu})$ where $\overline{\mu} = \max \{x_{v_a, C}^\mu \mid \mathcal{M}(\mathcal{C})\}$ and $\overline{\nu} = \min \{x_{v_a, C}^\nu \mid \mathcal{M}(\mathcal{C})\}$.

---

### Worked Example 6.4: Solving the MILP for `UrgentICUAdmission(patient_alex)`

We now take the completion forest from Example 6.3 and compute $\text{glb}(\mathcal{K}_{\text{ICU}}, \text{UrgentICUAdmission}(\text{patient\_alex}))$ under both **Zadeh** and **Łukasiewicz** semantics.

Let $r = x_{(v_a, v_l), \text{hasLabMarker}}$, $e = x_{v_l, \text{EL}}$, $a = x_{v_a, \text{AH}}$, $d = x_{v_a, \text{OD}}$, and $u = x_{v_a, \text{UIA}}$.
From $\mathcal{A}_{\text{ICU}}$:
$$
r^\mu \ge 0.90,\; r^\nu \le 0.05; \qquad e^\mu \ge 0.75,\; e^\nu \le 0.15; \qquad a^\mu \ge 0.80,\; a^\nu \le 0.10.
$$
From $\mathcal{T}_{\text{ICU}}$ at $v_a$:
- $G_1$: $S^*\bigl(S^*(N^*_s(a),\, I^*(r, e')),\, d\bigr) \ge_{L^*} (0.85, 0.05)$, where $e' = N^*_s(e) = (e^\nu, e^\mu)$.
  Notice that by De Morgan and quantifier duality, $S^*(N^*_s(a), I^*(r, N^*_s(e))) = N^*_s\bigl(T^*(a, T^*(r, e))\bigr)$! Let $w = T^*(a, T^*(r, e))$ be the antecedent degree of GCI 1 at $v_a$. Then $G_1$ simplifies to:
  $$
I^*(w, d) \ge_{L^*} (0.85, 0.05).
$$
- $G_2$: $I^*(d, u) \ge_{L^*} (0.90, 0.05)$.

#### Case A: Zadeh Semantics $(T^*_{\min}, S^*_{\max}, N^*_s, I^*_{KD})$
1. **Antecedent $w$:**
   - $T^*_{\min}(r, e) = (\min(r^\mu, e^\mu),\, \max(r^\nu, e^\nu)) \ge_{L^*} (\min(0.90, 0.75),\, \max(0.05, 0.15)) = (0.75, 0.15)$.
   - $w = T^*_{\min}(a, T^*_{\min}(r, e)) \ge_{L^*} (\min(0.80, 0.75),\, \max(0.10, 0.15)) = (0.75, 0.15)$, so $w^\mu \ge 0.75$ and $w^\nu \le 0.15$.
2. **GCI 1 ($I^*_{KD}(w, d) \ge_{L^*} (0.85, 0.05)$):**
   - $\max(w^\nu, d^\mu) \ge 0.85$. Using the MILP $\max$-gadget, since $w^\nu \le 0.15 < 0.85$, the solver is forced to pick $d^\mu \ge 0.85$.
   - $\min(w^\mu, d^\nu) \le 0.05$. Since $w^\mu \ge 0.75 > 0.05$, the solver is forced to pick $d^\nu \le 0.05$.
   - Hence $d^\mu \ge 0.85$ and $d^\nu \le 0.05$.
3. **GCI 2 ($I^*_{KD}(d, u) \ge_{L^*} (0.90, 0.05)$):**
   - $\max(d^\nu, u^\mu) \ge 0.90$. Since $d^\nu \le 0.05 < 0.90$, we must have $u^\mu \ge 0.90$.
   - $\min(d^\mu, u^\nu) \le 0.05$. Since $d^\mu \ge 0.85 > 0.05$, we must have $u^\nu \le 0.05$.
4. **MILP Optimum (Zadeh):**
   $$
\text{glb}_Z\bigl(\mathcal{K}_{\text{ICU}}, \text{UrgentICUAdmission}(\text{patient\_alex})\bigr) = (0.90,\, 0.05) \quad (\pi = 0.05).
$$

#### Case B: Łukasiewicz Semantics $(T^*_{L}, S^*_{L}, N^*_s, I^*_{L})$
1. **Antecedent $w$:**
   - $T^*_{L}(r, e) \ge_{L^*} (\max(0, 0.90 + 0.75 - 1),\, \min(1, 0.05 + 0.15)) = (0.65, 0.20)$.
   - $w = T^*_{L}(a, T^*_{L}(r, e)) \ge_{L^*} (\max(0, 0.80 + 0.65 - 1),\, \min(1, 0.10 + 0.20)) = (0.45, 0.30)$, so $w^\mu \ge 0.45$ and $w^\nu \le 0.30$.
2. **GCI 1 ($I^*_{L}(w, d) \ge_{L^*} (0.85, 0.05)$):**
   - $\min(1, w^\nu + d^\mu) \ge 0.85 \implies d^\mu \ge 0.85 - w^\nu \ge 0.85 - 0.30 = 0.55$.
   - $\max(0, w^\mu + d^\nu - 1) \le 0.05 \implies d^\nu \le 1.05 - w^\mu \le 1.05 - 0.45 = 0.60$.
   - Combined with lattice validity $d^\mu + d^\nu \le 1$ and $d^\mu \ge 0.55$, we obtain $d^\nu \le 1 - 0.55 = 0.45$.
   - Thus $d^\mu \ge 0.55$ and $d^\nu \le 0.45$.
3. **GCI 2 ($I^*_{L}(d, u) \ge_{L^*} (0.90, 0.05)$):**
   - $\min(1, d^\nu + u^\mu) \ge 0.90 \implies u^\mu \ge 0.90 - d^\nu \ge 0.90 - 0.45 = 0.45$.
   - $\max(0, d^\mu + u^\nu - 1) \le 0.05 \implies u^\nu \le 1.05 - d^\mu \le 1.05 - 0.55 = 0.50$.
   - Verify feasibility of $(u^\mu, u^\nu) = (0.45, 0.50)$: $0.45 + 0.50 = 0.95 \le 1$, and with $d = (0.55, 0.45)$ we have $I^*_{L}((0.55, 0.45), (0.45, 0.50)) = (\min(1, 0.90), \max(0, 0.05)) = (0.90, 0.05) \ge_{L^*} (0.90, 0.05)$.
4. **MILP Optimum (Łukasiewicz):**
   $$
\text{glb}_{L}\bigl(\mathcal{K}_{\text{ICU}}, \text{UrgentICUAdmission}(\text{patient\_alex})\bigr) = (0.45,\, 0.50) \quad (\pi = 0.05).
$$

> **Clinical & Algorithmic Takeaway:** Under Zadeh semantics, Kleene-Dienes implication acts as a crisp threshold gate once $w^\nu < 0.85$, yielding $\text{glb}_Z = (0.90, 0.05)$. Under Łukasiewicz semantics, uncertainty and hesitation compound linearly along the two-step clinical inference chain, attenuating the guaranteed support to $\mu^* = 0.45$ and allowing non-membership up to $\nu^* = 0.50$.

---

## 6.7 Chapter Summary

- **Formal Reasoning Tasks (Def. 6.1):** $\mathcal{IF}$-$\mathcal{ALC}$ reasoning comprises IF-KB consistency, $(\mu, \nu)$-concept satisfiability, IF-subsumption, and IF-instance checking.
- **Best Intuitionistic Fuzzy Degree Bounds (Def. 6.2):** $\text{glb}(\mathcal{K}, C(a))$ and $\text{lub}(\mathcal{K}, C(a))$ capture the tightest entailed lower and upper bounds in $(L^*, \le_{L^*})$ across all models of $\mathcal{K}$.
- **Reductions (Prop. 6.1):** Concept satisfiability, instance checking, subsumption, and BIFB queries all reduce to IF-KB consistency (or optimization over its constraint system), with care taken that negating $\ge_{L^*}$ splits into two scalar inequalities.
- **Tableau Calculus (Defs. 6.3–6.6, Thm. 6.1):** After NNF transformation, the $\mathcal{IF}$-$\mathcal{ALC}$ tableau maintains a completion forest $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ with symbolic $(x^\mu, x^\nu)$ variables. Subset blocking guarantees termination with general TBoxes, while soundness and completeness hold under both Zadeh and Łukasiewicz semantics.
- **MILP Encoding (Sec. 6.6):** Binary indicator variables $\delta \in \{0, 1\}$ with $M = 1$ linearize $\min/\max$ (Zadeh) and bounded sum/product (Łukasiewicz) constraints, enabling exact BIFB computation via MILP solvers.

---

## Exercises

1. **BIFB & Reductions:** Prove that for any consistent $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base $\mathcal{K}$ and concept $C$, $\text{glb}(\mathcal{K}, C(a)) \le_{L^*} \text{lub}(\mathcal{K}, C(a))$ always holds. Give an example of a knowledge base where $\text{glb}(\mathcal{K}, C(a)) = (0.4, 0.4)$ and $\text{lub}(\mathcal{K}, C(a)) = (0.7, 0.2)$.
2. **NNF Transformation:** Convert the following $\mathcal{IF}$-$\mathcal{ALC}$ concept and IF-GCI into Negation Normal Form:
   - Concept: $\neg\bigl(\exists R.(A \sqcap \neg B) \sqcup \forall S.\neg(C \sqcup D)\bigr)$
   - IF-GCI: $\langle \neg A \sqcap \forall R.B \sqsubseteq \neg \exists S.C,\; (0.70, 0.15) \rangle$
3. **Tableau Trace:** Modify $\mathcal{K}_{\text{ICU}}$ (Example 6.1) by adding the ABox assertion $\langle \text{UrgentICUAdmission}(\text{patient\_alex}) \preceq (0.80, 0.10) \rangle$. Show that the resulting knowledge base is **inconsistent** under Zadeh semantics by tracing the clash in $\mathcal{C}$, and check whether it remains consistent under Łukasiewicz semantics.
4. **Blocking with Cyclic TBoxes:** Consider the cyclic IF-TBox $\mathcal{T} = \{\langle A \sqsubseteq \exists R.A,\; (0.80, 0.10) \rangle\}$ and ABox $\mathcal{A} = \{\langle A(a) \succeq (0.90, 0.05) \rangle\}$. Trace the $\mathcal{IF}$-$\mathcal{ALC}$ tableau expansion starting from $v_a$ until a generated node is blocked. How many nodes are in the final completion forest?
5. **MILP Linearization:** Write out the complete MILP constraints (using binary variables $\delta \in \{0, 1\}$) for the Zadeh conjunction $z = T^*_{\min}(x, y)$ where $x = (x^\mu, x^\nu)$ and $y = (y^\mu, y^\nu)$, together with $z \ge_{L^*} (0.60, 0.20)$.
6. **Łukasiewicz BIFB Calculation:** Recompute $\text{glb}_{L}(\mathcal{K}_{\text{ICU}}, \text{UrgentICUAdmission}(\text{patient\_alex}))$ in Example 6.4 if the ABox assertion for `AcuteHypoxemia` is strengthened to $\langle \text{AcuteHypoxemia}(\text{patient\_alex}) \succeq (0.95, 0.02) \rangle$ and `ElevatedLactate` is strengthened to $\langle \text{ElevatedLactate}(\text{lactate\_reading}) \succeq (0.90, 0.05) \rangle$. Compare the result with $\text{glb}_Z$.

---

[← Previous: Chapter 5](./chapter-05-expressive-ifdl-extensions.md) | [Table of Contents](./README.md) | [Next: Chapter 7 →](./chapter-07-complexity-and-optimization.md)
