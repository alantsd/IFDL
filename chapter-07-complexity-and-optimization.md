# Chapter 7: Computational Complexity and Optimization

## Learning Objectives

By the end of this chapter, you will be able to:

1. **Classify** the worst-case computational complexity of $\mathcal{IF}$-$\mathcal{ALC}$ and its expressive extensions ($\mathcal{IF}$-$\mathcal{SHIQ}$, $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$) using standard complexity classes ($\text{PTime}$, $\text{NP}$, $\text{PSpace}$, $\text{ExpTime}$, $\text{NExpTime}$).
2. **Optimize** intuitionistic fuzzy tableau and MILP reasoning using **TBox absorption**, **lazy unfolding**, **semantic branching**, and **dependency-directed backtracking (backjumping)**.
3. **Apply** **$\alpha$-$\beta$ cut discretization** to reduce Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ reasoning to finitely many crisp Description Logic checks and construct $k$-grid approximations for continuous-degree knowledge bases.
4. **Formulate** and **execute** the polynomial-time completion algorithm for the tractable fragment **$\mathcal{IF}$-$\mathcal{EL}^{++}$** on large-scale ontologies.
5. **Design** Ontology-Based Data Access (OBDA) pipelines using **$\mathcal{IF}$-$\text{DL-Lite}$** by rewriting conjunctive queries into SQL over intuitionistic fuzzy relational databases.

---

## 7.1 Computational Complexity Preliminaries for IFDL

In Chapter 6, we developed a sound, complete, and terminating tableau-plus-MILP calculus for $\mathcal{IF}$-$\mathcal{ALC}$ and its expressive extensions. On a small clinical triage knowledge base $\mathcal{K}_{\text{triage}}$ with a handful of concepts and individuals, the tableau-MILP pipeline terminates in milliseconds. However, real-world knowledge bases—such as a SNOMED-CT-style biomedical ontology containing **100,000+ clinical concepts** or a hospital database storing **millions of patient lab records**—expose severe scalability bottlenecks.

To understand *why* naive IF-tableau reasoning slows down and *how* we can engineer practical reasoners, we first establish the formal complexity classes that govern Description Logic and Intuitionistic Fuzzy Description Logic reasoning.

**Definition 7.1 (Complexity Classes Relevant to IFDL).**
Let $\Sigma_{\text{in}}$ be a finite input alphabet and let $L \subseteq \Sigma_{\text{in}}^*$ be a decision problem (such as IF-KB consistency). For an input string $w$ of length $n = |w|$:
1. **$\text{PTime}$ (Polynomial Time):** The class of decision problems solvable by a deterministic Turing machine in time $O(n^k)$ for some constant $k \ge 1$.
2. **$\text{NP}$ (Nondeterministic Polynomial Time):** The class of decision problems solvable by a nondeterministic Turing machine in time $O(n^k)$ for some constant $k \ge 1$.
3. **$\text{PSpace}$ (Polynomial Space):** The class of decision problems solvable by a deterministic (or, by Savitch's Theorem, nondeterministic) Turing machine using at most $O(n^k)$ tape cells for some constant $k \ge 1$.
4. **$\text{ExpTime}$ (Exponential Time):** The class of decision problems solvable by a deterministic Turing machine in time $O(2^{n^k})$ for some constant $k \ge 1$.
5. **$\text{NExpTime}$ (Nondeterministic Exponential Time):** The class of decision problems solvable by a nondeterministic Turing machine in time $O(2^{n^k})$ for some constant $k \ge 1$.
6. **$\text{N2ExpTime}$ (Nondeterministic Doubly Exponential Time):** The class of decision problems solvable by a nondeterministic Turing machine in time $O(2^{2^{n^k}})$ for some constant $k \ge 1$.

These classes form the standard inclusion hierarchy:
$$
\text{PTime} \subseteq \text{NP} \subseteq \text{PSpace} \subseteq \text{ExpTime} \subseteq \text{NExpTime} \subseteq \text{N2ExpTime}.
$$
A decision problem $L$ is **$\mathcal{C}$-hard** for a complexity class $\mathcal{C}$ if every problem $L' \in \mathcal{C}$ is polynomial-time many-one reducible to $L$ ($L' \le_p L$), and **$\mathcal{C}$-complete** if $L \in \mathcal{C}$ and $L$ is $\mathcal{C}$-hard.

With these classes defined, we can state the exact worst-case complexity of reasoning in $\mathcal{IF}$-$\mathcal{ALC}$ and its expressive extensions.

**Theorem 7.1 (Worst-Case Complexity of $\mathcal{IF}$-$\mathcal{ALC}$ and Expressive IFDLs).**
Under Zadeh or Łukasiewicz intuitionistic fuzzy semantics (with rational degrees encoded in binary), the **IF-KB consistency** problem (and equivalently, concept satisfiability and IF-entailment) has the following worst-case complexities:
1. **$\mathcal{IF}$-$\mathcal{ALC}$ with an empty or acyclic IF-TBox:** **$\text{PSpace}$-complete**.
2. **$\mathcal{IF}$-$\mathcal{ALC}$ with a general IF-TBox (arbitrary IF-GCIs):** **$\text{ExpTime}$-complete**.
3. **$\mathcal{IF}$-$\mathcal{SHIQ}$ (with unary-coded number restrictions):** **$\text{ExpTime}$-complete** (and $\text{NExpTime}$-hard when extended with nominals to $\mathcal{IF}$-$\mathcal{SHOIQ}$).
4. **$\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$:** **$\text{N2ExpTime}$-complete**.

*Proof Sketch.*
**Lower Bounds:** As shown in Chapter 4, every crisp $\mathcal{ALC}$ (respectively $\mathcal{SHIQ}$, $\mathcal{SROIQ}(\mathbf{D})$) knowledge base $\mathcal{K}_{\text{crisp}}$ embeds faithfully into $\mathcal{IF}$-$\mathcal{ALC}$ (respectively $\mathcal{IF}$-$\mathcal{SHIQ}$, $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$) by annotating every TBox axiom with $(1, 0)$ and every ABox assertion with $\succeq (1, 0)$. Since this embedding is linear-time, all classical lower bounds transfer directly: $\text{PSpace}$-hardness for acyclic $\mathcal{ALC}$, $\text{ExpTime}$-hardness for general-TBox $\mathcal{ALC}$ and $\mathcal{SHIQ}$, and $\text{N2ExpTime}$-hardness for $\mathcal{SROIQ}(\mathbf{D})$.

**Upper Bounds:**
1. *Acyclic $\mathcal{IF}$-$\mathcal{ALC}$ in $\text{PSpace}$:* In the absence of cyclic GCIs, the tableau expansion depth is bounded polynomially in the size of the unfolded concepts. Using a depth-first **trace technique**, a $\text{PSpace}$ algorithm explores one branch of the completion tree at a time, retaining only the current path of polynomial length. Along each branch, the induced MILP system has polynomially many variables and constraints. Solving a polynomial-size MILP (or guessing the binary choices in $\text{NP} \subseteq \text{PSpace}$ and solving the resulting polynomial-size LP in $\text{PTime}$) requires only polynomial space.
2. *General-TBox $\mathcal{IF}$-$\mathcal{ALC}$ and $\mathcal{IF}$-$\mathcal{SHIQ}$ in $\text{ExpTime}$:* With general IF-GCIs, blocking (Chapter 6) bounds the number of distinct node types to at most exponential in $|\mathcal{K}|$. Under Zadeh semantics, the finite set of degrees appearing in $\mathcal{K}$ allows a polynomial-factor reduction to crisp $\mathcal{ALC}$ / $\mathcal{SHIQ}$ (detailed in Section 7.2.3), which is decidable in $\text{ExpTime}$. Under Łukasiewicz semantics, an exponential-time **type-elimination** algorithm enumerates all realizable $L^*$-node types (bounded exponentially by the linear-programming polytopes of the subconcepts) and checks consistency in $\text{ExpTime}$.
3. *$\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ in $\text{N2ExpTime}$:* Combining the doubly-exponential model-size bound of $\mathcal{SROIQ}(\mathbf{D})$ (due to complex role inclusions, nominals, inverse roles, and number restrictions) with nondeterministic guessing of the MILP integer variables yields a $\text{N2ExpTime}$ decision procedure. $\square$

### Worked Example 7.1: Why Naive $\mathcal{IF}$-$\mathcal{ALC}$ Reasoning Blows Up on a Biomedical Ontology

Consider a large-scale biomedical ontology $\mathcal{K}_{\text{bio}}$ modeled after SNOMED CT, containing **$100{,}000$ clinical concepts** and **$10{,}000$ general IF-GCIs** of the form:
$$
\langle \text{ClinicalCondition}_i \sqcap \text{RiskFactor}_i \sqsubseteq \text{Complication}_i,\; (\mu_i, \nu_i) \rangle, \quad i = 1, \dots, 10{,}000.
$$
In a naive $\mathcal{IF}$-$\mathcal{ALC}$ tableau reasoner (Chapter 6), every general IF-GCI $\langle C \sqsubseteq D, (\mu, \nu) \rangle$ is internalized as a disjunction $\neg C \sqcup D$ (or an IF-implication constraint) that must be applied to **every single individual node** $x$ in the completion graph.

Suppose we check the consistency of a single patient `patient_42` who has a simple wrist fracture. Even though none of the $10{,}000$ cardiovascular, pulmonary, or infectious-disease axioms apply to `patient_42`, the naive $\sqcup$-rule branches on $\neg(\text{ClinicalCondition}_i \sqcap \text{RiskFactor}_i) \sqcup \text{Complication}_i$ for all $i = 1, \dots, 10{,}000$. This creates up to $2^{10{,}000}$ tableau branches—before the MILP solver even evaluates a single numerical constraint!

The relationship between expressivity and worst-case complexity across the IFDL family is summarized in the following map.

```mermaid
flowchart LR
    DLLite["IF-DL-Lite<br/>Data: AC⁰ (SQL)<br/>CQ Combined: NP-complete"]
    ELPP["IF-EL++<br/>TBox/KB: PTime<br/>(No ¬, ⊔, ∀)"]
    ALC_Acyc["IF-ALC (Acyclic TBox)<br/>PSpace-complete"]
    ALC_Gen["IF-ALC (General TBox)<br/>ExpTime-complete"]
    SHIQ["IF-SHIQ<br/>ExpTime-complete"]
    SROIQ["IF-SROIQ(D)<br/>N2ExpTime-complete"]

    DLLite -->|"Add ∃R.C, role chains"| ELPP
    DLLite -->|"Add ¬, ⊔, ∀"| ALC_Acyc
    ELPP -->|"Add ¬, ⊔, ∀"| ALC_Gen
    ALC_Acyc -->|"Add general GCIs"| ALC_Gen
    ALC_Gen -->|"Add S, H, I, Q"| SHIQ
    SHIQ -->|"Add R, O, (D)"| SROIQ

    style DLLite fill:#d4edda,stroke:#28a745,color:#155724
    style ELPP fill:#d4edda,stroke:#28a745,color:#155724
    style ALC_Acyc fill:#fff3cd,stroke:#ffc107,color:#856404
    style ALC_Gen fill:#f8d7da,stroke:#dc3545,color:#721c24
    style SHIQ fill:#f8d7da,stroke:#dc3545,color:#721c24
    style SROIQ fill:#f5c6cb,stroke:#bd2130,color:#721c24
```

---

## 7.2 Tableau and MILP Optimization Techniques

To bridge the gap between theoretical worst-case complexity and practical performance on ontologies like $\mathcal{K}_{\text{bio}}$, modern IFDL reasoners employ three complementary optimizations: **TBox absorption with lazy unfolding**, **semantic branching with backjumping**, and **$\alpha$-$\beta$ cut discretization**.

### 7.2.1 TBox Absorption and Lazy Unfolding

The primary cause of the $2^{10{,}000}$ blowup in Worked Example 7.1 is eager application of general IF-GCIs to every node. **TBox absorption** eliminates general IF-GCIs by rewriting them into **primitive concept definitions** that are only triggered when the head concept is actually encountered.

**Definition 7.2 (TBox Absorption and Lazy Unfolding).**
Let $\mathcal{T}$ be an $\mathcal{IF}$-$\mathcal{ALC}$ TBox. Partition $\mathcal{T}$ into an **unfoldable part** $\mathcal{T}_u$ consisting of axioms of the form $\langle A \sqsubseteq C, (\mu, \nu) \rangle$ or $\langle A \equiv C, (\mu, \nu) \rangle$ (with $A \in N_C$), and a **general part** $\mathcal{T}_g = \mathcal{T} \setminus \mathcal{T}_u$.
1. **TBox Absorption:** A general IF-GCI $\langle A \sqcap C \sqsubseteq D, (\mu, \nu) \rangle \in \mathcal{T}_g$, where $A \in N_C$, is **absorbed** into $\mathcal{T}_u$ by replacing it with the unfoldable IF-axiom:
   $$
\langle A \sqsubseteq \neg C \sqcup D,\; (\mu, \nu) \rangle
$$
   (under Zadeh/Kleene-Dienes IF-semantics) or $\langle A \sqsubseteq C \Rightarrow_L D, (\mu, \nu) \rangle$ (under Łukasiewicz residuated IF-semantics). More generally, if a conjunction $A \sqcap C_1 \sqcap \dots \sqcap C_k \sqsubseteq D$ contains at least one atomic concept $A \in N_C$, it is absorbed into $A$.
2. **Lazy Unfolding:** During IF-tableau expansion, an axiom $\langle A \sqsubseteq C, (\mu, \nu) \rangle \in \mathcal{T}_u$ is **not** applied eagerly to every node $x$. Instead, it is unfolded **lazily** at node $x$ *only if* the BIFB constraint set at $x$ contains a positive assertion involving $A$ (specifically, $\langle A(x) \succeq (\alpha, \beta) \rangle$ with $\alpha > 0$ or an active MILP variable $\mu_A(x) > 0$).

**Proposition 7.1 (Soundness of IF-TBox Absorption).**
*Under both Zadeh (Kleene-Dienes) and Łukasiewicz intuitionistic fuzzy semantics, an IF-interpretation $\mathcal{I}$ satisfies $\langle A \sqcap C \sqsubseteq D, (\mu, \nu) \rangle$ if and only if $\mathcal{I}$ satisfies $\langle A \sqsubseteq \neg C \sqcup D, (\mu, \nu) \rangle$ (respectively $\langle A \sqsubseteq C \Rightarrow_L D, (\mu, \nu) \rangle$).*

*Proof.*
Let $d \in \Delta^{\mathcal{I}}$ with $a = A^{\mathcal{I}}(d)$, $c = C^{\mathcal{I}}(d)$, and $b = D^{\mathcal{I}}(d)$ in $L^*$.
- *Zadeh (Kleene-Dienes):* The implication is $I^*_{KD}(x, y) = N^*(x) \oplus y$, where $N^*(\mu_x, \nu_x) = (\nu_x, \mu_x)$ and $\oplus$ is componentwise $(\max, \min)$. By De Morgan's laws and associativity of $\oplus$ in $L^*$:
  $$
I^*_{KD}(a \otimes c, b) = N^*(a \otimes c) \oplus b = (N^*(a) \oplus N^*(c)) \oplus b = N^*(a) \oplus (N^*(c) \oplus b) = I^*_{KD}(a, \neg C^{\mathcal{I}}(d) \oplus b).
$$
- *Łukasiewicz:* By the residuation property of the Łukasiewicz IF-$t$-norm $\otimes_L$ and implication $\Rightarrow_L$ in $L^*$ (Chapter 1), for all $a, c, b \in L^*$:
  $$
I^*_L(a \otimes_L c, b) \ge_{L^*} (\mu, \nu) \iff a \otimes_L c \otimes_L (\mu, \nu) \le_{L^*} b \iff a \otimes_L (\mu, \nu) \le_{L^*} (c \Rightarrow_L b) \iff I^*_L(a, c \Rightarrow_L b) \ge_{L^*} (\mu, \nu).
$$
Thus both forms have identical models. $\square$

### Worked Example 7.2: Absorbing Clinical Guidelines in $\mathcal{K}_{\text{bio}}$

Consider the following IF-GCI from our SNOMED-style biomedical ontology $\mathcal{K}_{\text{bio}}$:
$$
\langle \text{Pneumonia} \sqcap \text{Hypoxemia} \sqsubseteq \text{SevereRespiratoryInfection},\; (0.85, 0.05) \rangle.
$$
Without absorption, the reasoner must test $\neg(\text{Pneumonia} \sqcap \text{Hypoxemia}) \sqcup \text{SevereRespiratoryInfection}$ on every patient, including `fracture_patient_09`. Using **TBox absorption**, we rewrite this axiom into $\mathcal{T}_u$ as:
$$
\langle \text{Pneumonia} \sqsubseteq \neg \text{Hypoxemia} \sqcup \text{SevereRespiratoryInfection},\; (0.85, 0.05) \rangle.
$$
With **lazy unfolding**, when checking `fracture_patient_09` (who has $\text{WristFracture}$ and no $\text{Pneumonia}$ assertion), the axiom is **never unfolded**, reducing the $2^{10{,}000}$ irrelevant branches to zero.

---

### 7.2.2 Semantic Branching and Dependency-Directed Backtracking (Backjumping)

Even after TBox absorption, genuine disjunctions and numerical MILP splits remain. Naive **syntactic branching** on $C \sqcup D$ explores $\{C\}$ in Branch 1 and $\{D\}$ in Branch 2. If Branch 1 fails, Branch 2 may still satisfy $C$ in a slightly different way, repeating the same failed search. Furthermore, chronological backtracking steps back one choice point at a time, even when the clash was caused by a much earlier decision.

**Definition 7.3 (Semantic Branching and Dependency-Directed Backtracking for IF-Tableau + MILP).**
1. **Semantic Branching:** When splitting on an IF-disjunction or a threshold choice at node $x$ (for instance, whether $C$ holds at threshold $(\alpha, \beta)$), the reasoner creates **mutually exclusive** branches:
   - *Branch 1:* Add $\langle C(x) \succeq (\alpha, \beta) \rangle$.
   - *Branch 2:* Add $\langle D(x) \succeq (\alpha, \beta) \rangle$ **together with** the explicit negation/exclusion constraint $\langle C(x) \not\succeq (\alpha, \beta) \rangle$ (encoded in the MILP as $\mu_C(x) \le \alpha - \epsilon$ or $\nu_C(x) \ge \beta + \epsilon$ via a binary indicator variable).
2. **Dependency-Directed Backtracking (Backjumping):** Every tableau assertion and MILP constraint $c$ is tagged with a **dependency set** $\text{dep}(c) \subseteq \mathbb{N}$ recording the indices of the branching choice points that introduced or derived $c$. Whenever the MILP solver detects infeasibility, it extracts an **Irreducible Inconsistent Subsystem (IIS)**—a minimal subset of constraints $\mathcal{C}_{\text{IIS}}$ whose removal of any single constraint restores feasibility. The **clash dependency set** is:
   $$
\mathcal{D}_{\text{clash}} = \bigcup_{c \in \mathcal{C}_{\text{IIS}}} \text{dep}(c).
$$
   If $\mathcal{D}_{\text{clash}} = \emptyset$, the KB is unsatisfiable. When both branches of the current choice point $c$ are exhausted, the reasoner combines their clash dependency sets into $\mathcal{D}_{\text{comb}} \setminus \{c\}$ and **backjumps** directly to $b^* = \max(\mathcal{D}_{\text{comb}} \setminus \{c\})$, discarding all intermediate choice points $b$ with $b > b^*$.

### Worked Example 7.3: Backjumping an IIS Clash in Clinical Triage

Suppose the IF-tableau reasoner makes four sequential branching choices for `patient_p1`:
- **Choice 1** ($\text{dep} = \{1\}$): $\langle \text{ViralPneumonia}(\text{patient\_p1}) \succeq (0.80, 0.05) \rangle$.
- **Choice 2** ($\text{dep} = \{2\}$): $\langle \text{ElevatedCholesterol}(\text{patient\_p1}) \succeq (0.60, 0.20) \rangle$ (unrelated lipid panel).
- **Choice 3** ($\text{dep} = \{3\}$): $\langle \text{NormalCreatinine}(\text{patient\_p1}) \succeq (0.90, 0.05) \rangle$ (unrelated renal panel).
- **Choice 4** ($\text{dep} = \{4\}$): $\langle \text{BacterialPneumonia}(\text{patient\_p1}) \succeq (0.75, 0.10) \rangle$.

Now the MILP solver checks the global disjointness axiom $\langle \text{ViralPneumonia} \sqcap \text{BacterialPneumonia} \sqsubseteq \bot, (0.70, 0.20) \rangle$ ($\text{dep} = \emptyset$). Under Łukasiewicz semantics, Choice 1 and Choice 4 require $\mu_{\text{VP}} \ge 0.80$ and $\mu_{\text{BP}} \ge 0.75$, giving $\mu_{\text{VP} \sqcap \text{BP}} \ge \max(0, 0.80 + 0.75 - 1) = 0.55$, which violates the disjointness upper bound $\nu_{\bot} = 0 \implies \mu_{\text{VP} \sqcap \text{BP}} \le 1 - 0.70 = 0.30$.

The MILP solver returns the IIS consisting of `{Choice 1, Choice 4, Disjointness Axiom}`. Computing the clash dependency set yields:
$$
\mathcal{D}_{\text{clash}} = \{1\} \cup \{4\} \cup \emptyset = \{1, 4\}.
$$
When Choice 4 is flipped and also fails, the remaining dependency set is $\{1\}$. Instead of chronologically backtracking through Choice 3 (`NormalCreatinine`) and Choice 2 (`ElevatedCholesterol`), the reasoner **backjumps directly to Choice 1**, pruning the entire subtree of unrelated lab-panel combinations.

---

### 7.2.3 $\alpha$-$\beta$ Cut Discretization and Approximation

Under **Zadeh** intuitionistic fuzzy semantics ($\otimes = (\min, \max)$, $\oplus = (\max, \min)$, $N^*(\mu, \nu) = (\nu, \mu)$), no arithmetic addition or subtraction of degrees occurs. Consequently, the exact numerical values of $\mu$ and $\nu$ only matter up to their relative order! This allows us to eliminate the MILP solver altogether.

**Definition 7.4 ($\alpha$-$\beta$ Cut Discretization for Zadeh $\mathcal{IF}$-$\mathcal{ALC}$).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be a Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base.
1. **Degree Vocabulary ($\Lambda_{\mathcal{K}}$):** Let $\Lambda_{\mathcal{K}} \subset [0, 1]$ be the finite set of all membership and non-membership values appearing in $\mathcal{K}$, together with their $1 - x$ complements and endpoints $\{0, 1\}$:
   $$
\Lambda_{\mathcal{K}} = \{0, 1\} \cup \{d, 1 - d \mid d \text{ appears as } \mu \text{ or } \nu \text{ in } \mathcal{K}\}.
$$
2. **$L^*$ $(\alpha, \beta)$-Cut:** For an IF-interpretation $\mathcal{I}$ and $(\alpha, \beta) \in L^*$, the **$L^*$ $(\alpha, \beta)$-cut** of a concept $C$ is the crisp set:
   $$
C^{\mathcal{I}}_{(\alpha, \beta)} = \{x \in \Delta^{\mathcal{I}} \mid \mu_{C^{\mathcal{I}}}(x) \ge \alpha \text{ and } \nu_{C^{\mathcal{I}}}(x) \le \beta\}.
$$
3. **Discrete Crisp Reduction ($\mathcal{K}_{\Lambda}$):** Introduce fresh crisp concept names $A_{\ge \alpha}$ and $A_{\le \beta}$ (and role names $R_{\ge \alpha}, R_{\le \beta}$) for each $\alpha, \beta \in \Lambda_{\mathcal{K}}$, along with crisp ordering axioms $A_{\ge \alpha'} \sqsubseteq A_{\ge \alpha}$ for $\alpha' > \alpha$, $A_{\le \beta'} \sqsubseteq A_{\le \beta}$ for $\beta' < \beta$, and lattice-validity axioms $A_{\ge \alpha} \sqsubseteq A_{\le 1 - \alpha}$ (enforcing $\mu + \nu \le 1$, since $\mu \ge \alpha \implies \nu \le 1 - \alpha$). Every IF-axiom in $\mathcal{K}$ is translated into finitely many crisp $\mathcal{ALC}$ axioms over these cut concepts, reducing Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ consistency to **crisp $\mathcal{ALC}$ consistency**.
4. **$k$-Grid Approximation:** If $\mathcal{K}$ contains many distinct degrees (e.g., sensor readings with 4 decimal places), a **$k$-grid approximation** maps each degree $(\mu, \nu)$ to a grid point in $\Gamma_k = \{0, \frac{1}{k}, \frac{2}{k}, \dots, 1\}$ by rounding $\mu$ down to $\lfloor k\mu \rfloor / k$ and $\nu$ down to $\lfloor k\nu \rfloor / k$ (preserving $\mu + \nu \le 1$), bounding $|\Lambda_{\mathcal{K}}| \le k + 1$.

### Worked Example 7.4: Discretizing Zadeh Clinical Thresholds

Suppose a Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ ontology $\mathcal{K}_{\text{cut}}$ contains:
- $\langle \text{COVID19}(\text{patient\_p1}) \succeq (0.60, 0.20) \rangle$
- $\langle \text{COVID19} \sqsubseteq \text{ViralPneumonia},\; (0.80, 0.10) \rangle$.

The degree vocabulary is $\Lambda_{\mathcal{K}} = \{0, 0.10, 0.20, 0.40, 0.60, 0.80, 0.90, 1\}$. Instead of invoking an MILP solver, the discrete crisp reduction $\mathcal{K}_{\Lambda}$ translates the ABox assertion into crisp assertions:
$$
\text{COVID19}_{\ge 0.60}(\text{patient\_p1}), \qquad \text{COVID19}_{\le 0.20}(\text{patient\_p1}),
$$
and translates the Kleene-Dienes Zadeh IF-GCI $\langle \text{COVID19} \sqsubseteq \text{ViralPneumonia}, (0.80, 0.10) \rangle$ into crisp inclusions over the cut concepts (e.g., $\text{COVID19}_{\le 0.20} \sqsubseteq \text{ViralPneumonia}_{\ge 0.80}$, since $\max(\nu_{\text{COVID19}}, \mu_{\text{VP}}) \ge 0.80$ with $\nu_{\text{COVID19}} \le 0.20$ forces $\mu_{\text{VP}} \ge 0.80$). A standard crisp $\mathcal{ALC}$ reasoner then resolves the entire KB without numerical optimization.

---

## 7.3 Tractable IFDL Fragments

While TBox absorption, backjumping, and $\alpha$-$\beta$ cuts dramatically accelerate $\mathcal{IF}$-$\mathcal{ALC}$, its worst-case complexity remains $\text{ExpTime}$-complete. For ontologies with $100{,}000+$ concepts or relational databases with millions of rows, we turn to **tractable fragments** that sacrifice negation ($\neg$) and disjunction ($\sqcup$) to achieve **polynomial-time ($\text{PTime}$)** or **$\text{AC}^0$ SQL-rewritable** reasoning.

### 7.3.1 $\mathcal{IF}$-$\mathcal{EL}^{++}$: Polynomial-Time Classification for Large Ontologies

The crisp Description Logic $\mathcal{EL}^{++}$ underpins the OWL 2 EL profile and is the standard language for large biomedical ontologies such as SNOMED CT. Its intuitionistic fuzzy counterpart, **$\mathcal{IF}$-$\mathcal{EL}^{++}$**, retains polynomial-time classification while supporting positive evidence $\mu$, counter-evidence $\nu$, and hesitation $\pi$.

**Definition 7.5 (The Tractable Fragment $\mathcal{IF}$-$\mathcal{EL}^{++}$).**
1. **Syntax:** $\mathcal{IF}$-$\mathcal{EL}^{++}$ concepts are formed from $N_C$, $N_R$, and $N_I$ using the grammar:
   $$
C, D ::= \top \mid A \mid \{a\} \mid C \sqcap D \mid \exists R.C \mid p(f_1, \dots, f_k)
$$
   where $\{a\}$ is a nominal and $p(f_1, \dots, f_k)$ is a concrete domain predicate. **Crucially, $\mathcal{IF}$-$\mathcal{EL}^{++}$ forbids negation ($\neg$), disjunction ($\sqcup$), and universal restriction ($\forall R.C$).**
   An $\mathcal{IF}$-$\mathcal{EL}^{++}$ knowledge base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ contains:
   - IF-GCIs $\langle C \sqsubseteq D, (\mu, \nu) \rangle$,
   - IF-Role Inclusions $\langle R_1 \circ \dots \circ R_n \sqsubseteq S, (\mu, \nu) \rangle$, and
   - IF-ABox assertions $\langle A(a) \succeq (\mu, \nu) \rangle$ and $\langle R(a, b) \succeq (\mu, \nu) \rangle$.
2. **$L^*$-Semantics:** $\mathcal{IF}$-$\mathcal{EL}^{++}$ is interpreted over $L^*$ using **Zadeh** ($\min$/$\max$) or **Gödel-style** $t$-norm semantics (where $\otimes$ is componentwise $(\min, \max)$ and implication is residuated, or Zadeh thresholds).
3. **Normal Form and Completion Algorithm:** Every $\mathcal{IF}$-$\mathcal{EL}^{++}$ TBox can be normalized in linear time (by introducing fresh concept names) into four normal forms:
   - (NF1) $\langle A_1 \sqcap A_2 \sqsubseteq B, (\mu, \nu) \rangle$
   - (NF2) $\langle A \sqsubseteq \exists R.B, (\mu, \nu) \rangle$
   - (NF3) $\langle \exists R.A \sqsubseteq B, (\mu, \nu) \rangle$
   - (NF4) $\langle A \sqsubseteq B, (\mu, \nu) \rangle$ (and role inclusions $\langle R \sqsubseteq S, (\mu, \nu) \rangle$, $\langle R_1 \circ R_2 \sqsubseteq S, (\mu, \nu) \rangle$).

   The **$\mathcal{IF}$-$\mathcal{EL}^{++}$ Completion Algorithm** maintains two data structures:
   - For each concept $A \in N_C$, a mapping $S(A)$ storing pairs $(B, (\mu_B, \nu_B)) \in N_C \times L^*$ representing the current best known lower bound on $A \sqsubseteq B$. Initially, $S(A) = \{(A, (1,0)), (\top, (1,0))\}$.
   - For each role $R \in N_R$, a mapping $R_{\text{rel}}$ storing triples $(A, B, (\mu_R, \nu_R))$ representing $A \sqsubseteq \exists R.B$ with degree $(\mu_R, \nu_R)$.

   The algorithm applies the following **completion rules** until a fixed point is reached (updating $(B, (\mu, \nu))$ in $S(A)$ via componentwise $(\max, \min)$ whenever a stronger bound in $\ge_{L^*}$ is derived):
   - **CR1:** If $(B, (\mu_1, \nu_1)) \in S(A)$ and $\langle B \sqsubseteq C, (\mu_2, \nu_2) \rangle \in \mathcal{T}$, add $(C, (\mu_1, \nu_1) \otimes (\mu_2, \nu_2))$ to $S(A)$.
   - **CR2:** If $(B_1, (\mu_1, \nu_1)), (B_2, (\mu_2, \nu_2)) \in S(A)$ and $\langle B_1 \sqcap B_2 \sqsubseteq C, (\mu_3, \nu_3) \rangle \in \mathcal{T}$, add $(C, (\mu_1, \nu_1) \otimes (\mu_2, \nu_2) \otimes (\mu_3, \nu_3))$ to $S(A)$.
   - **CR3:** If $(B, (\mu_1, \nu_1)) \in S(A)$ and $\langle B \sqsubseteq \exists R.C, (\mu_2, \nu_2) \rangle \in \mathcal{T}$, add $(C, (\mu_1, \nu_1) \otimes (\mu_2, \nu_2))$ to $R_{\text{rel}}(A, R)$.
   - **CR4:** If $(A, B, (\mu_1, \nu_1)) \in R_{\text{rel}}$, $(C, (\mu_2, \nu_2)) \in S(B)$, and $\langle \exists R.C \sqsubseteq D, (\mu_3, \nu_3) \rangle \in \mathcal{T}$, add $(D, (\mu_1, \nu_1) \otimes (\mu_2, \nu_2) \otimes (\mu_3, \nu_3))$ to $S(A)$.
   - **CR5 (Role Chain):** If $(A, B, (\mu_1, \nu_1)) \in R_{1,\text{rel}}$, $(B, C, (\mu_2, \nu_2)) \in R_{2,\text{rel}}$, and $\langle R_1 \circ R_2 \sqsubseteq S, (\mu_3, \nu_3) \rangle \in \mathcal{T}$, add $(A, C, (\mu_1, \nu_1) \otimes (\mu_2, \nu_2) \otimes (\mu_3, \nu_3))$ to $S_{\text{rel}}$.

**Theorem 7.2 (Polynomial-Time Reasoning in $\mathcal{IF}$-$\mathcal{EL}^{++}$).**
*Under Zadeh or Gödel $t$-norm semantics, the $\mathcal{IF}$-$\mathcal{EL}^{++}$ completion algorithm is sound and complete for IF-concept subsumption and IF-KB consistency, performing at most $O(|\mathcal{K}|^4)$ table updates and terminating in **polynomial time** ($\text{PTime}$).*

*Proof Sketch.*
Normalization adds at most linearly many fresh concept names, so $|N_C|$ remains $O(|\mathcal{K}|)$. Under Zadeh or Gödel $t$-norms ($\otimes = (\min, \max)$), no new numerical values are created during rule applications: every derived degree $(\mu, \nu)$ uses only values from the finite degree set $\Lambda_{\mathcal{K}}$ of size at most $2|\mathcal{K}|$. There are at most $|N_C|^2$ pairs in $S$ and $|N_R| \cdot |N_C|^2$ triples in $R_{\text{rel}}$. Each update strictly increases a pair's degree in the $L^*$ order, which can happen at most $|\Lambda_{\mathcal{K}}|$ times per entry, yielding at most $O(|\mathcal{K}|^4)$ table updates. Since each rule check takes polynomial time in $|\mathcal{K}|$, the entire fixed-point computation terminates in $\text{PTime}$. $\square$

### Worked Example 7.5: Classifying a 100,000-Concept SNOMED-Style IF-Ontology

Consider classifying a fragment of our 100,000-concept SNOMED-style ontology in $\mathcal{IF}$-$\mathcal{EL}^{++}$:
1. $\langle \text{BacterialPneumonia} \sqsubseteq \text{Pneumonia},\; (1.00, 0.00) \rangle$
2. $\langle \text{Pneumonia} \sqsubseteq \exists \text{findingSite}.\text{LungStructure},\; (0.95, 0.00) \rangle$
3. $\langle \exists \text{findingSite}.\text{LungStructure} \sqsubseteq \text{RespiratoryDisorder},\; (0.90, 0.05) \rangle$.

Starting with $S(\text{BacterialPneumonia}) = \{(\text{BacterialPneumonia}, (1,0))\}$:
- **CR1** derives $(\text{Pneumonia}, (1.00, 0.00)) \in S(\text{BacterialPneumonia})$.
- **CR3** derives $(\text{BacterialPneumonia}, \text{LungStructure}, (0.95, 0.00)) \in \text{findingSite}_{\text{rel}}$.
- **CR4** (using $(\text{LungStructure}, (1,0)) \in S(\text{LungStructure})$) derives:
  $$
(\text{RespiratoryDisorder},\; (0.95, 0.00) \otimes (1.00, 0.00) \otimes (0.90, 0.05)) = (\text{RespiratoryDisorder}, (0.90, 0.05)) \in S(\text{BacterialPneumonia}).
$$
Unlike $\mathcal{IF}$-$\mathcal{ALC}$—which branches exponentially and invokes MILP—$\mathcal{IF}$-$\mathcal{EL}^{++}$ classifies all $100{,}000+$ clinical concepts in a single deterministic polynomial-time pass without any branching or MILP calls.

---

### 7.3.2 $\mathcal{IF}$-$\text{DL-Lite}$: Ontology-Based Data Access (OBDA)

While $\mathcal{IF}$-$\mathcal{EL}^{++}$ excels at classifying large TBoxes, many enterprise and hospital systems store **millions of ABox facts** in relational databases (PostgreSQL, Oracle, SQL Server). Loading millions of rows into memory for tableau or completion reasoning is infeasible. **$\mathcal{IF}$-$\text{DL-Lite}$** solves this by enabling **Ontology-Based Data Access (OBDA)**, where queries are rewritten using the TBox into pure SQL and executed directly by the relational database engine.

**Definition 7.6 (The Tractable Fragment $\mathcal{IF}$-$\text{DL-Lite}$).**
1. **Syntax:** Let $A \in N_C$ and $R \in N_R$. $\mathcal{IF}$-$\text{DL-Lite}$ distinguishes **basic concepts** $B$, **general concepts** $C$, and **basic roles** $Q$:
   $$
B ::= A \mid \exists R \mid \exists R^-, \qquad C ::= B \mid \neg B, \qquad Q ::= R \mid R^-.
$$
   An $\mathcal{IF}$-$\text{DL-Lite}$ TBox $\mathcal{T}$ consists of:
   - **Positive inclusions:** $\langle B_1 \sqsubseteq B_2, (\mu, \nu) \rangle$ and $\langle Q_1 \sqsubseteq Q_2, (\mu, \nu) \rangle$,
   - **Negative (disjointness) inclusions:** $\langle B_1 \sqsubseteq \neg B_2, (\mu, \nu) \rangle$ and $\langle Q_1 \sqsubseteq \neg Q_2, (\mu, \nu) \rangle$.
   The ABox $\mathcal{A}$ is stored as a relational database where each tuple is annotated with $(\mu, \nu) \in L^*$.
2. **First-Order / SQL Query Rewriting:** Given an IF-threshold $(\alpha, \beta) \in L^*$ and a **Conjunctive Query (CQ)** $q(\vec{x}) \leftarrow \exists \vec{y}\, \bigwedge_i P_i(\vec{z}_i)$ over $\Sigma$, the **query rewriting algorithm** (`PerfectRef-IF`) uses the positive inclusions of $\mathcal{T}$ backwards (e.g., replacing $B_2(x)$ with $B_1(x)$ whenever $\langle B_1 \sqsubseteq B_2, (\mu, \nu) \rangle \in \mathcal{T}$) to produce a finite **Union of Conjunctive Queries (UCQ)** $q_{\mathcal{T}}$.

Because $q_{\mathcal{T}}$ is a finite UCQ with threshold predicates $\mu \ge \alpha$ and $\nu \le \beta$, it translates directly into a standard **SQL `UNION` query** over the relational database. Consequently, **data complexity** (measuring runtime as a function of database size $|\mathcal{A}|$ for a fixed TBox and query) is in **$\text{AC}^0$** (constant parallel time, strictly inside $\text{PTime}$).

```mermaid
flowchart TB
    User["User / Clinician<br/>IF-Conjunctive Query q(x) with threshold (α, β)"]
    Rewriter["IF-DL-Lite Query Rewriter<br/>(Uses IF-TBox T backwards)"]
    SQL["Union of SQL Queries<br/>SELECT patient_id, mu, nu ... WHERE mu >= α AND nu <= β"]
    DB[("Hospital Relational DB<br/>(Millions of IF-annotated Lab & Diagnosis Rows)")]
    Results["Ranked IF-Answers<br/>(patient_id, μ, ν, π)"]

    User --> Rewriter
    Rewriter --> SQL
    SQL --> DB
    DB --> Results

    style Rewriter fill:#e2e3e5,stroke:#383d41,color:#383d41
    style DB fill:#d1ecf1,stroke:#0c5460,color:#0c5460
    style Results fill:#d4edda,stroke:#155724,color:#155724
```

### Worked Example 7.6: Querying a Hospital Relational Database of Patient Lab Records

Suppose a hospital stores patient diagnoses and lab records in two relational tables:
- `DIAGNOSIS_COVID19(patient_id, mu, nu)`
- `LAB_BACT_PNEUMONIA(patient_id, mu, nu)`

The $\mathcal{IF}$-$\text{DL-Lite}$ TBox $\mathcal{T}_{\text{hosp}}$ contains:
1. $\langle \text{COVID19} \sqsubseteq \text{ViralPneumonia},\; (0.95, 0.00) \rangle$
2. $\langle \text{ViralPneumonia} \sqsubseteq \text{RespiratoryInfection},\; (1.00, 0.00) \rangle$
3. $\langle \text{BacterialPneumonia} \sqsubseteq \text{RespiratoryInfection},\; (1.00, 0.00) \rangle$.

A clinician issues the IF-query: *"Find all patients with `RespiratoryInfection` at threshold $\succeq (0.70, 0.15)$."*

Under Zadeh semantics ($\min/\max$), `PerfectRef-IF` rewrites the query `RespiratoryInfection(x)` backwards through $\mathcal{T}_{\text{hosp}}$ into the UCQ:
$$
q_{\mathcal{T}}(x) \leftarrow \text{RespiratoryInfection}(x) \;\cup\; \text{ViralPneumonia}(x) \;\cup\; \text{BacterialPneumonia}(x) \;\cup\; \text{COVID19}(x).
$$
Notice that for `COVID19`, the propagated threshold requires $\min(0.95, \mu_{\text{COVID19}}) \ge 0.70$ and $\max(0.00, \nu_{\text{COVID19}}) \le 0.15$, which simplifies to $\mu \ge 0.70 \text{ AND } \nu \le 0.15$. The rewriter emits the following standard SQL query:

```sql
SELECT patient_id, LEAST(0.95, mu) AS mu, nu
FROM DIAGNOSIS_COVID19
WHERE mu >= 0.70 AND nu <= 0.15
UNION
SELECT patient_id, mu, nu
FROM LAB_BACT_PNEUMONIA
WHERE mu >= 0.70 AND nu <= 0.15;
```

The hospital's relational database executes this SQL query using existing B-tree indexes in milliseconds, without ever loading the ontology into a tableau reasoner.

---

## 7.4 Chapter Summary

- **Complexity Landscape (Def 7.1, Theorem 7.1):** Reasoning in $\mathcal{IF}$-$\mathcal{ALC}$ is $\text{PSpace}$-complete for acyclic TBoxes and $\text{ExpTime}$-complete for general TBoxes; $\mathcal{IF}$-$\mathcal{SHIQ}$ is $\text{ExpTime}$-complete, and $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ is $\text{N2ExpTime}$-complete.
- **Tableau & MILP Optimizations (Defs 7.2–7.4):**
  - *TBox absorption and lazy unfolding* convert general IF-GCIs into primitive concept definitions, preventing exponential branching on irrelevant individuals.
  - *Semantic branching and backjumping* eliminate redundant search and use MILP Irreducible Inconsistent Subsystems (IIS) to skip irrelevant choice points.
  - *$\alpha$-$\beta$ cut discretization* reduces Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ to finitely many crisp $\mathcal{ALC}$ checks, avoiding MILP altogether.
- **Tractable Fragments (Defs 7.5–7.6, Theorem 7.2):**
  - *$\mathcal{IF}$-$\mathcal{EL}^{++}$* drops $\neg$, $\sqcup$, and $\forall$ to achieve $\text{PTime}$ classification for 100,000+ concept ontologies via deterministic completion rules.
  - *$\mathcal{IF}$-$\text{DL-Lite}$* supports Ontology-Based Data Access (OBDA) by rewriting IF-conjunctive queries into SQL ($\text{AC}^0$ data complexity) over relational databases.

---

## Exercises

**Exercise 7.1 (Complexity Classification).**
Explain why adding a single cyclic general IF-GCI $\langle \text{ChronicPatient} \sqsubseteq \exists \text{hasFollowUp}.\text{ChronicPatient}, (0.90, 0.05) \rangle$ to an otherwise acyclic $\mathcal{IF}$-$\mathcal{ALC}$ TBox shifts the worst-case complexity from $\text{PSpace}$-complete to $\text{ExpTime}$-complete. Why does the trace technique fail in the presence of cycles?

**Exercise 7.2 (TBox Absorption).**
Given the general IF-GCI $\langle \text{Sepsis} \sqcap \text{Hypotension} \sqcap \exists \text{hasLab}.\text{HighLactate} \sqsubseteq \text{SepticShock}, (0.90, 0.02) \rangle$:
1. Absorb this axiom into the atomic concept `Sepsis` under Zadeh (Kleene-Dienes) IF-semantics.
2. Explain why lazy unfolding will not trigger this absorbed axiom for a patient who has `Hypotension` and `HighLactate` but no positive assertion for `Sepsis` (Wait: check whether absorbing into `Sepsis` is still sound when `Sepsis` is not asserted—justify using Proposition 7.1!).

**Exercise 7.3 (Backjumping with IIS).**
Suppose a tableau-MILP reasoner makes 5 branching choices: Choice 1 ($\text{dep}=\{1\}$), Choice 2 ($\text{dep}=\{2\}$), Choice 3 ($\text{dep}=\{3\}$), Choice 4 ($\text{dep}=\{4\}$), and Choice 5 ($\text{dep}=\{5\}$). The MILP solver reports infeasibility with an IIS containing constraints from Choice 2, Choice 5, and a global TBox axiom ($\text{dep}=\emptyset$). Which choice points are skipped when Choice 5's alternative branch also fails with an IIS involving only Choice 2 and Choice 5?

**Exercise 7.4 ($\alpha$-$\beta$ Cut Discretization).**
Let $\mathcal{K}$ be a Zadeh $\mathcal{IF}$-$\mathcal{ALC}$ KB containing the axioms:
- $\langle A(a) \succeq (0.75, 0.15) \rangle$
- $\langle A \sqsubseteq B, (0.80, 0.10) \rangle$
- $\langle B \sqcap C \sqsubseteq \bot, (0.70, 0.20) \rangle$.
Construct the degree vocabulary $\Lambda_{\mathcal{K}}$ and determine the minimum membership degree $\mu_B(a)$ and maximum non-membership degree $\nu_B(a)$ forced by the $(\alpha, \beta)$-cuts.

**Exercise 7.5 ($\mathcal{IF}$-$\mathcal{EL}^{++}$ Completion Trace).**
Normalize the following $\mathcal{IF}$-$\mathcal{EL}^{++}$ axioms and trace the completion rules (CR1–CR4) under Zadeh semantics to find the derived subsumption degree of `AcuteAsthma` $\sqsubseteq$ `AirwayObstruction`:
1. $\langle \text{AcuteAsthma} \sqsubseteq \text{Asthma} \sqcap \exists \text{hasSymptom}.\text{Wheezing},\; (0.95, 0.00) \rangle$
2. $\langle \text{Asthma} \sqcap \exists \text{hasSymptom}.\text{Wheezing} \sqsubseteq \text{AirwayObstruction},\; (0.85, 0.05) \rangle$.

**Exercise 7.6 ($\mathcal{IF}$-$\text{DL-Lite}$ SQL Rewriting).**
Extend Worked Example 7.6 with a new table `LAB_INFLUENZA(patient_id, mu, nu)` and the TBox axiom $\langle \text{Influenza} \sqsubseteq \text{ViralPneumonia}, (0.85, 0.05) \rangle$. Write the rewritten SQL query for `RespiratoryInfection(x)` at threshold $\succeq (0.75, 0.10)$.

---

[← Previous: Chapter 6](./chapter-06-reasoning-tasks-and-tableau-algorithms.md) | [Table of Contents](./README.md) | [Next: Chapter 8 →](./chapter-08-forward-chaining-reasoning.md)
