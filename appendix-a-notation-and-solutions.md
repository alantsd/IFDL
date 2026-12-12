# Appendix A: Master Notation Reference and Selected Exercise Solutions

This appendix serves as a self-contained reference for all mathematical symbols, logical operators, and complexity classes used throughout the textbook, followed by worked solutions and hints for the end-of-chapter exercises.

---

## A.1 Master Notation and Symbol Reference

### A.1.1 Set Theory & Intuitionistic Fuzzy Logic (Chapter 1)

| Symbol | Name / Meaning | Formal Definition / Domain | First Defined |
| :--- | :--- | :--- | :--- |
| $X$ | Universe of discourse (domain) | Non-empty set of objects | Ch. 1, Def. 1.1 |
| $\chi_A(x)$ | Crisp characteristic function of $A \subseteq X$ | $\chi_A : X \to \{0, 1\}$ | Ch. 1, Def. 1.2 |
| $\mu_A(x)$ | Membership degree of $x$ in (intuitionistic) fuzzy set $A$ | $\mu_A : X \to [0, 1]$ | Ch. 1, Def. 1.3 & 1.5 |
| $A_\alpha$, $\operatorname{supp}(A)$ | $\alpha$-cut and support of a fuzzy set $A$ | $A_\alpha = \{x \mid \mu_A(x) \ge \alpha\}$; $\operatorname{supp}(A) = \{x \mid \mu_A(x) > 0\}$ | Ch. 1, Def. 1.4 |
| $\nu_A(x)$ | Non-membership degree of $x$ in IFS $A$ | $\nu_A : X \to [0, 1]$ with $\mu_A(x) + \nu_A(x) \le 1$ | Ch. 1, Def. 1.5 |
| $\pi_A(x)$ | Hesitation margin (indeterminacy) of $x$ in IFS $A$ | $\pi_A(x) = 1 - \mu_A(x) - \nu_A(x) \in [0, 1]$ | Ch. 1, Def. 1.6 |
| $L^*$ | Intuitionistic fuzzy value (IFV) lattice | $\{(\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1\}$ | Ch. 1, Def. 1.7 |
| $\le_{L^*}$ | Lattice partial order on $L^*$ | $(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2) \iff \mu_1 \le \mu_2 \land \nu_1 \ge \nu_2$ | Ch. 1, Def. 1.7 |
| $\sqcap_{L^*}, \sqcup_{L^*}$ | Lattice meet (infimum) and join (supremum) on $L^*$ | $(\min(\mu_1,\mu_2), \max(\nu_1,\nu_2))$ and $(\max(\mu_1,\mu_2), \min(\nu_1,\nu_2))$ | Ch. 1, Def. 1.7 |
| $1_{L^*}, 0_{L^*}$ | Top and bottom elements of $L^*$ | $1_{L^*} = (1, 0)$ (full truth); $0_{L^*} = (0, 1)$ (full falsity) | Ch. 1, Def. 1.7 |
| $S(\mu, \nu)$ | Score function on $L^*$ | $S(\mu, \nu) = \mu - \nu \in [-1, 1]$ | Ch. 1, Def. 1.8 |
| $H(\mu, \nu)$ | Accuracy function on $L^*$ | $H(\mu, \nu) = \mu + \nu \in [0, 1]$ | Ch. 1, Def. 1.8 |
| $N^*, N^*_s$ | IF negation and standard involutive IF negation | $N^*_s(\mu, \nu) = (\nu, \mu)$ | Ch. 1, Def. 1.9 |
| $T^*$ | IF $t$-norm (conjunction on $L^*$) | Commutative, associative, monotone, identity $1_{L^*}$ ($T^*_Z \equiv T^*_{\min}$, $T^*_{\L} \equiv T^*_L$, $T^*_P \equiv T^*_{\text{prod}}$) | Ch. 1, Def. 1.10 |
| $S^*$ | IF $t$-conorm (disjunction on $L^*$) | Commutative, associative, monotone, identity $0_{L^*}$ ($S^*_Z \equiv S^*_{\max}$, $S^*_{\L} \equiv S^*_L$, $S^*_P$) | Ch. 1, Def. 1.11 |
| $I^*$ | IF implication ($I^*_{KD}, I^*_{\L} \equiv I^*_L, I^*_G, I^*_P$) | Antitonic in 1st arg, monotonic in 2nd arg, boundary conditions | Ch. 1, Def. 1.12 |

---

### A.1.2 Classical & Fuzzy Description Logics (Chapters 2–3)

| Symbol | Name / Meaning | Formal Definition / Role | First Defined |
| :--- | :--- | :--- | :--- |
| $N_C, N_R, N_I$ | Vocabulary sets of a DL signature $\Sigma$ | Atomic concepts ($N_C$), atomic roles ($N_R$), individuals ($N_I$) | Ch. 2, Def. 2.1 |
| $\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}}$ | Interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ | Non-empty domain $\Delta^{\mathcal{I}}$ and interpretation function $\cdot^{\mathcal{I}}$ | Ch. 2, Def. 2.3 |
| $\mathcal{T}$ | TBox (Terminological Box) | Finite set of GCIs ($C \sqsubseteq D$) and equivalences ($C \equiv D$) | Ch. 2, Def. 2.4 |
| $\mathcal{A}$ | ABox (Assertional Box) | Finite set of concept assertions $C(a)$ and role assertions $R(a, b)$ | Ch. 2, Def. 2.5 |
| $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ | Knowledge Base (KB) | Pair of TBox and ABox | Ch. 2, Def. 2.5 |
| $\mathcal{ALC}$ | Attributive Language with Complements | $\top, \bot, A, \neg C, C \sqcap D, C \sqcup D, \exists R.C, \forall R.C$ | Ch. 2, Def. 2.2 |
| $f$-$\mathcal{ALC}$ | Fuzzy $\mathcal{ALC}$ over $[0, 1]$ | $A^{\mathcal{I}} : \Delta^{\mathcal{I}} \to [0, 1]$, $R^{\mathcal{I}} : \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}} \to [0, 1]$ | Ch. 3, Def. 3.1–3.2 |
| $\text{bed}(\mathcal{K}, C(a))$ | Best Entailment Degree in $f$-$\mathcal{ALC}$ | $\sup\{\alpha \in [0, 1] \mid \mathcal{K} \models \langle C(a) \ge \alpha \rangle\}$ | Ch. 3, Def. 3.4 |

---

### A.1.3 Intuitionistic Fuzzy Description Logics (Chapters 4–6)

| Symbol | Name / Meaning | Formal Definition / Role | First Defined |
| :--- | :--- | :--- | :--- |
| $\mathcal{IF}$-$\mathcal{ALC}$ | Intuitionistic Fuzzy $\mathcal{ALC}$ | $\mathcal{ALC}$ concepts with $L^*$-interpretations and graded axioms | Ch. 4, Def. 4.1–4.5 |
| $\langle C \sqsubseteq D, (\mu, \nu) \rangle$ | IF General Concept Inclusion (IF-GCI) | Satisfied iff $\forall x \in \Delta^{\mathcal{I}}, \; I^*(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x)) \ge_{L^*} (\mu, \nu)$ | Ch. 4, Def. 4.2 & 4.5 |
| $\langle C(a) \succeq (\mu, \nu) \rangle$ | Lower-bound IF-ABox assertion (also $\preceq$) | Satisfied iff $C^{\mathcal{I}}(a^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$ (resp. $\le_{L^*}$) | Ch. 4, Def. 4.2 & 4.5 |
| $\mathcal{IF}$-$\mathcal{SHI}$ | $\mathcal{IF}$-$\mathcal{ALC}$ + Transitivity ($\mathcal{S}$), Hierarchies ($\mathcal{H}$), Inverses ($\mathcal{I}$) | Adds $\text{Trans}(R)$, $\langle R \sqsubseteq S, (\mu, \nu) \rangle$, and $R^-$ | Ch. 5, Def. 5.1–5.3 |
| $\mathcal{IF}$-$\mathcal{SHIN}$ | $\mathcal{IF}$-$\mathcal{SHI}$ + Unqualified Number Restrictions ($\mathcal{N}$) | Adds $(\ge n \, R)$ and $(\le n \, R)$ for simple roles $R$ | Ch. 5, Def. 5.4 |
| $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ | Full expressive IFDL with concrete domains ($\mathbf{D}$) | Adds role chains ($\mathcal{R}$), nominals ($\mathcal{O}$), $\exists R.\text{Self}$, qualified number restrictions ($\mathcal{Q}$), and IF-datatypes | Ch. 5, Sec. 5.3–5.4 |
| $m_{\text{very}}, m_{\text{somewhat}}$ | IF linguistic modifiers (hedges) | $m_{\text{very}}(\mu,\nu) = (\mu^2, 1-(1-\nu)^2)$; $m_{\text{somewhat}}(\mu,\nu) = (\sqrt{\mu}, 1-\sqrt{1-\nu})$ | Ch. 5, Def. 5.7 |
| $\text{glb}(\mathcal{K}, C(a))$ | Greatest Lower Bound (BIFB) in $L^*$ | $\bigsqcup_{\le_{L^*}} \{(\mu,\nu) \in L^* \mid \mathcal{K} \models \langle C(a) \succeq (\mu,\nu) \rangle\}$ | Ch. 6, Def. 6.2 |
| $\text{lub}(\mathcal{K}, C(a))$ | Least Upper Bound (BIFB) in $L^*$ | $\bigsqcap_{\le_{L^*}} \{(\mu,\nu) \in L^* \mid \mathcal{K} \models \langle C(a) \preceq (\mu,\nu) \rangle\}$ | Ch. 6, Def. 6.2 |
| $\text{nnf}(C)$, $\text{NNF}$ | Negation Normal Form | Negation $\neg$ pushed inward to appear only before $A \in N_C$ | Ch. 6, Def. 6.3 |
| $\mathcal{F} = (V, E, \mathcal{L}, \mathcal{C})$ | IF-completion forest | Nodes $V$, edges $E$, concept/role labels $\mathcal{L}$, constraint system $\mathcal{C}$ | Ch. 6, Def. 6.4 |
| $\mathcal{C}$ | Symbolic constraint system / MILP | Linear/MILP constraints over $(x^\mu, x^\nu) \in L^*$ and binary $\delta \in \{0, 1\}$ | Ch. 6, Def. 6.4 & Sec. 6.6 |

---

### A.1.4 Complexity & Tractable Fragments (Chapter 7)

| Symbol | Name / Meaning | Formal Definition / Complexity | First Defined |
| :--- | :--- | :--- | :--- |
| $\text{PTime}$ | Polynomial Time | Deterministic time $O(n^k)$; e.g., $\mathcal{IF}$-$\mathcal{EL}^{++}$ classification | Ch. 7, Thm. 7.2 |
| $\text{PSpace}$ | Polynomial Space | Polynomial working memory; e.g., $\mathcal{IF}$-$\mathcal{ALC}$ with acyclic TBox | Ch. 7, Thm. 7.1 |
| $\text{ExpTime}$ | Exponential Time | Time $O(2^{p(n)})$; e.g., $\mathcal{IF}$-$\mathcal{ALC}$ and $\mathcal{IF}$-$\mathcal{SHIQ}$ with general TBoxes | Ch. 7, Thm. 7.1 |
| $\text{N2ExpTime}$ | Nondeterministic Doubly Exponential Time | Complexity of $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ | Ch. 7, Thm. 7.1 |
| $\text{AC}^0$ | Constant-depth polynomial-size circuits | Data complexity of SQL-rewritable $\mathcal{IF}$-$\text{DL-Lite}$ OBDA queries | Ch. 7, Sec. 7.3.2 |
| $\Lambda_{\mathcal{K}}$ | Degree vocabulary for $\alpha$-$\beta$ cuts | $\{0, 1\} \cup \{d, 1-d \mid d \text{ appears in } \mathcal{K}\}$ | Ch. 7, Def. 7.4 |
| $\mathcal{IF}$-$\mathcal{EL}^{++}$ | Tractable IFDL for large TBoxes | Allows $\top, A, \{a\}, \sqcap, \exists R.C$; forbids $\neg, \sqcup, \forall R.C$ ($\text{PTime}$) | Ch. 7, Def. 7.5 |
| $\mathcal{IF}$-$\text{DL-Lite}$ | Tractable IFDL for OBDA | Rewrites IF-CQs into SQL `UNION` queries ($\text{AC}^0$ data complexity) | Ch. 7, Def. 7.6 |

---

## A.2 Selected Solutions and Hints to Chapter Exercises

### Chapter 1: From Crisp Sets to Intuitionistic Fuzzy Sets

**Exercise 1.1 (Crisp vs. Fuzzy vs. IFS Modeling)**
1. **Crisp set:**
   $$\chi_{\text{Unhealthy}}(x) = \begin{cases} 1, & \text{if } c(x) \ge 35.0, \\ 0, & \text{if } c(x) < 35.0. \end{cases}$$
2. **Piecewise-linear fuzzy membership:**
   $$\mu_{\text{Unhealthy}}(x) = \begin{cases} 0, & \text{if } c(x) \le 12.0, \\ \dfrac{c(x) - 12.0}{55.0 - 12.0} = \dfrac{c(x) - 12.0}{43.0}, & \text{if } 12.0 < c(x) < 55.0, \\ 1, & \text{if } c(x) \ge 55.0. \end{cases}$$
   For the $0.5$-cut, solve $\frac{c(x) - 12.0}{43.0} \ge 0.5 \implies c(x) \ge 12.0 + 21.5 = 33.5\;\mu\text{g/m}^3$. Thus $\text{Unhealthy}_{0.5} = \{x \in X \mid c(x) \ge 33.5\}$.
3. **IFS representation of an uncalibrated sensor:** At $c(x) = 40.0$, the raw fuzzy membership is $\frac{40 - 12}{43} \approx 0.651$. Because the sensor has not been calibrated in six months, its reliability is degraded, so we assign a large hesitation margin $\pi$—for example, $(\mu, \nu) = (0.40, 0.15)$ with $\pi = 0.45$—retaining modest positive evidence while explicitly recording epistemic uncertainty.

**Exercise 1.2 ($\alpha$-Cuts and Fuzzy Recovery)**
Fix $x \in X$. By Definition 1.4, $x \in A_\alpha \iff \mu_A(x) \ge \alpha$ (for $\alpha \in (0, 1]$, and $A_0 = X$ trivially satisfies $\mu_A(x) \ge 0$). Thus the set $\{\alpha \in [0, 1] \mid x \in A_\alpha\}$ equals the closed interval $[0, \mu_A(x)]$, whose supremum is $\mu_A(x)$. $\blacksquare$

**Exercise 1.3 (Lattice Operations and Incomparability in $L^*$)**
Given $a = (0.65, 0.25)$, $b = (0.55, 0.15)$, $c = (0.70, 0.20)$, $d = (0.50, 0.30)$:
1. **Comparable pairs** under $(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2) \iff \mu_1 \le \mu_2 \land \nu_1 \ge \nu_2$:
   - $d \le_{L^*} a$ ($0.50 \le 0.65$ and $0.30 \ge 0.25$)
   - $d \le_{L^*} b$ ($0.50 \le 0.55$ and $0.30 \ge 0.15$)
   - $d \le_{L^*} c$ ($0.50 \le 0.70$ and $0.30 \ge 0.20$)
   - $a \le_{L^*} c$ ($0.65 \le 0.70$ and $0.25 \ge 0.20$)
   *(The pairs $\{a, b\}$ and $\{b, c\}$ are incomparable.)*
2. **Lattice operations:**
   - $a \sqcap_{L^*} b = (\min(0.65, 0.55), \max(0.25, 0.15)) = (0.55, 0.25)$.
   - $a \sqcup_{L^*} b = (\max(0.65, 0.55), \min(0.25, 0.15)) = (0.65, 0.15)$.
   - $(a \sqcap_{L^*} b) \sqcup_{L^*} d = (0.55, 0.25) \sqcup_{L^*} (0.50, 0.30) = (0.55, 0.25)$.
3. **Total order $\preceq$ via $S(\mu, \nu) = \mu - \nu$ and $H(\mu, \nu) = \mu + \nu$:**
   - $S(d) = 0.20$
   - $S(b) = 0.40$, $H(b) = 0.70$
   - $S(a) = 0.40$, $H(a) = 0.90$
   - $S(c) = 0.50$
   Ascending order: $d \prec b \prec a \prec c$.

**Exercise 1.4 (Verification of $I^*_L$ Axioms)**
Let $a = (\mu_1, \nu_1), b = (\mu_2, \nu_2) \in L^*$.
- *Closure in $L^*$:* Clearly $\mu' = \min(1, 1 - \mu_1 + \mu_2, 1 - \nu_2 + \nu_1) \in [0, 1]$ and $\nu' = \max(0, \nu_2 - \nu_1) \in [0, 1]$. If $\nu_2 \le \nu_1$, then $\nu' = 0$ and $\mu' + \nu' = \mu' \le 1$. If $\nu_2 > \nu_1$, then $\nu' = \nu_2 - \nu_1$ and $\mu' \le 1 - \nu_2 + \nu_1$, so $\mu' + \nu' \le (1 - \nu_2 + \nu_1) + (\nu_2 - \nu_1) = 1$.
- *Boundary & Reflexivity:*
  - $I^*_L((0, 1), (\mu_2, \nu_2)) = (\min(1, 1+\mu_2, 2-\nu_2), \max(0, \nu_2 - 1)) = (1, 0) = 1_{L^*}$.
  - $I^*_L((\mu_1, \nu_1), (1, 0)) = (\min(1, 2-\mu_1, 1+\nu_1), \max(0, -\nu_1)) = (1, 0) = 1_{L^*}$.
  - $I^*_L((1, 0), (0, 1)) = (\min(1, 0, 0), \max(0, 1)) = (0, 1) = 0_{L^*}$.
  - $I^*_L(a, a) = (\min(1, 1, 1), \max(0, 0)) = (1, 0) = 1_{L^*}$.

**Exercise 1.5 (Sensor Fusion with $T^*, S^*, I^*$)**
For $a = (0.40, 0.20)$ and $b = (0.80, 0.10)$:
1. **Zadeh / Kleene–Dienes:** $T^*_{\min}(a, b) = (0.40, 0.20)$; $S^*_{\max}(a, b) = (0.80, 0.10)$; $I^*_{KD}(a, b) = (\max(0.20, 0.80), \min(0.40, 0.10)) = (0.80, 0.10)$.
2. **Łukasiewicz:** $T^*_L(a, b) = (0.20, 0.30)$; $S^*_L(a, b) = (1.00, 0.00)$; $I^*_L(a, b) = (\min(1, 1.40, 1.10), \max(0, -0.10)) = (1.00, 0.00)$.
3. **Product & Gödel:** $T^*_P(a, b) = (0.32, 0.20 + 0.10 - 0.02) = (0.32, 0.28)$; $S^*_P(a, b) = (0.40 + 0.80 - 0.32, 0.02) = (0.88, 0.02)$; since $0.40 \le 0.80$ and $0.20 \ge 0.10$, $I^*_G(a, b) = (1, 0)$.

**Exercise 1.6 (Hesitation Margin Under Standard Operations)**
$$\pi_{T^*_P(a, b)} = 1 - \mu_1\mu_2 - (\nu_1 + \nu_2 - \nu_1\nu_2) = (1 - \nu_1)(1 - \nu_2) - \mu_1\mu_2.$$
If $\pi_1 = \pi_2 = 0$, then $1 - \nu_1 = \mu_1$ and $1 - \nu_2 = \mu_2$, so $\pi_{T^*_P(a, b)} = \mu_1\mu_2 - \mu_1\mu_2 = 0$.

---

### Chapter 2: Classical Description Logics

**Exercise 2.1 (Syntax and Translation)**
1. $\mathcal{ALC}$ cannot express "a physician who treats at least one patient..." because `treatedBy` is directed from `Patient` to `Physician` and $\mathcal{ALC}$ lacks inverse roles ($\mathcal{I}$). (In $\mathcal{ALCI}$, this is $\text{Physician} \sqcap \exists \text{treatedBy}^-.(\text{Patient} \sqcap \exists \text{diagnosedWith}.\text{ViralInfection})$.)
2. $\text{Patient} \sqcap \exists \text{hasSymptom}.\text{Fever} \sqcap \neg \exists \text{hasSymptom}.\text{Cough} \sqcap \forall \text{treatedBy}.\text{Physician}$.
3. $\text{Disease} \sqcap \neg \text{ViralInfection} \sqcap \neg \text{BacterialInfection}$.

**Exercise 2.2 (Semantic Evaluation)**
Using $\Delta^{\mathcal{I}} = \{p_1, p_2, d_1, s_1, s_2, v_1\}$ from Example 2.3:
1. $(\exists \text{hasSymptom}.\text{Fever})^{\mathcal{I}} = \{p_1\}$, while $(\neg \exists \text{hasSymptom}.\text{Cough})^{\mathcal{I}} = \Delta^{\mathcal{I}} \setminus \{p_1\}$. Their intersection is $\emptyset$.
2. $p_1$ has `hasSymptom` successor $s_2 \notin \text{Fever}^{\mathcal{I}}$, so $p_1$ is excluded. All other elements have no `hasSymptom` successors, so they satisfy the universal restriction vacuously: $\{p_2, d_1, s_1, s_2, v_1\}$.
3. $(\text{Patient} \sqcup \text{Physician})^{\mathcal{I}} = \{p_1, p_2, d_1\}$ and $(\exists \text{treatedBy}.\top)^{\mathcal{I}} = \{p_1, p_2\}$, so the intersection is $\{p_1, p_2\}$.

**Exercise 2.3 (Open-World Assumption)**
1. Take $\mathcal{I}_1$ to be the interpretation $\mathcal{I}$ from Example 2.3: $\mathcal{I}_1 \models \mathcal{K}_{\text{hosp}}$, and $\text{bob}^{\mathcal{I}_1} = p_2$ has no `diagnosedWith` pairs, so $p_2 \notin (\exists \text{diagnosedWith}.\text{Disease})^{\mathcal{I}_1}$.
2. Define $\mathcal{I}_2$ identically to $\mathcal{I}$ except $\text{diagnosedWith}^{\mathcal{I}_2} = \{(p_1, v_1), (p_2, v_1)\}$. Then $\mathcal{I}_2 \models \mathcal{K}_{\text{hosp}}$ and $p_2 \in (\exists \text{diagnosedWith}.\text{Disease})^{\mathcal{I}_2}$, so $p_2 \notin (\forall \text{diagnosedWith}.\bot)^{\mathcal{I}_2}$.

**Exercise 2.4 (Reduction to KB Unsatisfiability)**
1. $(\mathcal{T}_{\text{hosp}}, \mathcal{A}_{\text{hosp}} \cup \{(\text{CriticalCase} \sqcap \neg \text{Patient})(x_{\text{fresh}})\})$.
2. $(\mathcal{T}_{\text{hosp}}, \mathcal{A}_{\text{hosp}} \cup \{(\neg \exists \text{hasSymptom}.\text{Symptom})(\text{alice})\})$.

**Exercise 2.5 (Vacuous Truth and Role Axioms)**
Both claims are **true**:
- If $x \in (\forall R.C)^{\mathcal{I}}$ and $(x, y) \in R^{\mathcal{I}}$, then $y \in C^{\mathcal{I}} \subseteq D^{\mathcal{I}}$, so $x \in (\forall R.D)^{\mathcal{I}}$.
- If $x \in (\exists R.C)^{\mathcal{I}}$, there exists $y$ with $(x, y) \in R^{\mathcal{I}}$ and $y \in C^{\mathcal{I}} \subseteq D^{\mathcal{I}}$, so $x \in (\exists R.D)^{\mathcal{I}}$.

**Exercise 2.6 (Expressive Extensions)**
1. $\mathcal{Q}$: $\text{Patient} \sqsubseteq (\ge 2\, \text{treatedBy}.\text{Physician})$.
2. $\mathcal{H}$: $\text{hasSymptom} \sqsubseteq \text{hasClinicalFinding}$.
3. $\mathcal{I}$ and $\mathcal{O}$: $\text{Physician} \sqcap \exists \text{treatedBy}^-.\{\text{alice}\} \sqsubseteq \text{Specialist}$.

---

### Chapter 3: Fuzzy Description Logics

**Exercise 3.1 (Concept Evaluation)**
- **(a) Zadeh semantics:**
  - $(\exists \text{adjacentTo}.\text{CongestedRoad})^{\mathcal{I}}(s_1) = \max(\min(0.7, 0.9), \min(0.5, 0.4), \min(0.0, 0.0)) = \max(0.7, 0.4, 0.0) = 0.7$.
  - $(\forall \text{adjacentTo}.\text{CongestedRoad})^{\mathcal{I}}(s_1) = \min(\max(0.3, 0.9), \max(0.5, 0.4), \max(1.0, 0.0)) = \min(0.9, 0.5, 1.0) = 0.5$.
- **(b) Łukasiewicz semantics:**
  - $(\exists \text{adjacentTo}.\text{CongestedRoad})^{\mathcal{I}}(s_1) = \max(\max(0, 0.7+0.9-1), \max(0, 0.5+0.4-1), 0) = 0.6$.
  - $(\forall \text{adjacentTo}.\text{CongestedRoad})^{\mathcal{I}}(s_1) = \min(\min(1, 0.3+0.9), \min(1, 0.5+0.4), 1) = \min(1.0, 0.9, 1.0) = 0.9$.

**Exercise 3.2 (Best Entailment Degree)**
Under Gödel semantics, $(\text{HP} \sqcap \text{SZ})^{\mathcal{I}}(z_3) \ge \min(0.7, 0.9) = 0.7$. If $\text{AQA}^{\mathcal{I}}(z_3) < 0.7$, then $(\text{HP} \sqcap \text{SZ})^{\mathcal{I}}(z_3) \Rightarrow_G \text{AQA}^{\mathcal{I}}(z_3) = \text{AQA}^{\mathcal{I}}(z_3) < 0.7 < 0.85$, violating $\mathcal{T}$. Setting $\text{HP}^{\mathcal{I}}(z_3) = 0.7$, $\text{SZ}^{\mathcal{I}}(z_3) = 0.9$, and $\text{AQA}^{\mathcal{I}}(z_3) = 0.7$ yields $0.7 \Rightarrow_G 0.7 = 1.0 \ge 0.85$. Thus $\text{bed}(\mathcal{K}, \text{AirQualityAlert}(z_3)) = 0.7$.

**Exercise 3.3 (Self-Subsumption in Zadeh vs. Residuated Logics)**
For any $a \in [0, 1]$, $a \Rightarrow_{KD} a = \max(1 - a, a) \ge 0.5$, so $\langle A \sqsubseteq A, 0.5 \rangle$ always holds; at $a = 0.5$, $\max(0.5, 0.5) = 0.5 < 0.6$, falsifying $\langle A \sqsubseteq A, 0.6 \rangle$. In residuated logics (Łukasiewicz, Gödel, Product), $a \Rightarrow a = 1$ for all $a \in [0, 1]$.

**Exercise 3.4 (De Morgan Duality for Quantifiers)**
Let $\Delta^{\mathcal{I}} = \{a, b\}$ with $R^{\mathcal{I}}(a, b) = 0.5$, $C^{\mathcal{I}}(b) = 0.25$, and $R^{\mathcal{I}}(a, a) = 0$. Under Product semantics, $R^{\mathcal{I}}(a, b) \Rightarrow_P C^{\mathcal{I}}(b) = 0.25 / 0.5 = 0.5$, so $(\neg \forall R.C)^{\mathcal{I}}(a) = 1 - 0.5 = 0.5$, whereas $(\exists R.\neg C)^{\mathcal{I}}(a) = 0.5 \times (1 - 0.25) = 0.375$. Neither inequality holds in general (e.g., for $R^{\mathcal{I}}(a, b) = 0.8$ and $C^{\mathcal{I}}(b) = 0.6$, $(\neg \forall R.C)^{\mathcal{I}}(a) = 1 - 0.6/0.8 = 0.25 < 0.32 = 0.8 \times 0.4 = (\exists R.\neg C)^{\mathcal{I}}(a)$).

**Exercise 3.5 (Unsatisfiable Fuzzy ABox)**
Under Łukasiewicz semantics, $A^{\mathcal{I}}(x_0) \ge 0.7$ and $B^{\mathcal{I}}(x_0) \le 0.4$ force $A^{\mathcal{I}}(x_0) \Rightarrow_L B^{\mathcal{I}}(x_0) = \min(1, 1 - A^{\mathcal{I}}(x_0) + B^{\mathcal{I}}(x_0)) \le 1 - 0.7 + 0.4 = 0.7 < 0.8$, violating $\mathcal{T}$. Thus the KB is unsatisfiable.

**Exercise 3.6 (Modeling the Epistemic Gap)**
*Hint:* Replacing an offline sensor with $0.5$ fabricates counter-evidence ($0.5$ against) that drags down a true reading ($0.85 \to 0.675$, potentially missing an alert), and cannot distinguish this missing-sensor state from two working sensors reporting $0.85$ and $0.50$. Using $(\mu, \nu)$ keeps $\mu$ and $\nu$ separate and records the missing sensor in $\pi$.

---

### Chapter 4: Syntax and Semantics of $\mathcal{IF}$-$\mathcal{ALC}$

**Exercise 4.1 (Concept Evaluation under Multiple Logics)**
At $p_2$, only $y = f_1$ has non-trivial `hasLabFinding`: $(0.15, 0.70)$ with `GGO`$(f_1) = (0.60, 0.15)$.
- **Zadeh:** $\exists \mapsto T^*_Z((0.15, 0.70), (0.60, 0.15)) = (0.15, 0.70)$ ($\pi = 0.15$); $\forall \mapsto I^*_{KD}((0.15, 0.70), (0.60, 0.15)) = (0.70, 0.15)$ ($\pi = 0.15$).
- **Łukasiewicz:** $\exists \mapsto T^*_{\L}((0.15, 0.70), (0.60, 0.15)) = (0.00, 0.85)$ ($\pi = 0.15$); $\forall \mapsto I^*_{\L}((0.15, 0.70), (0.60, 0.15)) = (1.00, 0.00)$ ($\pi = 0.00$).

**Exercise 4.2 (Duality Verification)**
From Worked Example 4.2, $(\exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1) = (0.85, 0.05)$, so $(\neg \exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1) = N^*_s(0.85, 0.05) = (0.05, 0.85)$. For $\forall \text{hasSymptom}.\neg\text{HighFever}$:
- At $s_1$: $I^*_{KD}((0.90, 0.05), (0.05, 0.85)) = (0.05, 0.85)$.
- At $s_2$: $I^*_{KD}((0.70, 0.10), (0.85, 0.10)) = (0.85, 0.10)$.
- At $p_1, p_2, f_1$: $(1, 0)$.
The lattice meet is $(0.05, 0.85)$, matching Theorem 4.1(4).

**Exercise 4.3 (IF-GCI Satisfaction)**
At $p_1$, $\text{VP}(p_1) = (0.75, 0.10)$ and $\text{BP}(p_1) = (0.20, 0.60)$.
- **(a) Zadeh:** $T^*_Z = (0.20, 0.60)$, and $I^*_{KD}((0.20, 0.60), (0, 1)) = (0.60, 0.20) \not\ge_{L^*} (0.70, 0.20)$ (since $0.60 < 0.70$). **Not satisfied.**
- **(b) Łukasiewicz:** $T^*_{\L} = (0.00, 0.70)$, and $I^*_{\L}((0.00, 0.70), (0, 1)) = (0.70, 0.30) \not\ge_{L^*} (0.70, 0.20)$ (since $0.30 > 0.20$). **Not satisfied.**

**Exercise 4.4 (Hesitation Monotonicity)**
Here $\mu_A + \nu_A = 0.70$ and $\mu_B + \nu_B = 0.60$. Under $T^*_Z$, $\pi_{A \sqcap B} = 1 - (\min(\mu_A, \mu_B) + \max(\nu_A, \nu_B))$.
- **Minimum $\pi_{A \sqcap B} = 0.30 = \min(\pi_A, \pi_B)$:** Achieved by $A = (0.50, 0.20)$ and $B = (0.50, 0.10)$, giving $T^*_Z = (0.50, 0.20)$ ($\pi = 0.30$).
- **Maximum $\pi_{A \sqcap B} = 0.40 = \max(\pi_A, \pi_B)$:** Since either $\mu_A \le \mu_B$ (so $\min + \max \ge \mu_A + \nu_A = 0.70$) or $\mu_B < \mu_A$ (so $\min + \max \ge \mu_B + \nu_B = 0.60$), we always have $\pi_{A \sqcap B} \le 0.40$. Achieved by $A = (0.70, 0.00)$ and $B = (0.60, 0.00)$, giving $T^*_Z = (0.60, 0.00)$ ($\pi = 0.40$).

**Exercise 4.5 (Non-Equivalence of IF-Implication Choices)**
Take Gödel IF implication $I^*_G$ (Definition 1.12). Let $\Delta^{\mathcal{I}} = \{x, y\}$, $R^{\mathcal{I}}(x, y) = (0.5, 0.2)$, $C^{\mathcal{I}}(y) = (0.6, 0.2)$ (and $R^{\mathcal{I}}(x, x) = (0, 1)$). Then $T^*_Z(R^{\mathcal{I}}(x, y), C^{\mathcal{I}}(y)) = (0.5, 0.2)$, so $(\neg \exists R.C)^{\mathcal{I}}(x) = (0.2, 0.5)$. Meanwhile $(\neg C)^{\mathcal{I}}(y) = (0.2, 0.6)$ and $I^*_G((0.5, 0.2), (0.2, 0.6)) = (0.2, 0.6)$, so $(\forall R.\neg C)^{\mathcal{I}}(x) = (0.2, 0.6) \neq (0.2, 0.5)$.

---

### Chapter 5: Expressive IFDL Extensions

**Exercise 5.1 (Transitive Composition Under Different $t$-Norms)**
Using $T^*_{\min}$ on Worked Example 5.1:
- Path 1 ($\text{corpA} \to \text{shellB} \to \text{shellC}$): $T^*_{\min}((0.85, 0.05), (0.70, 0.15)) = (0.70, 0.15)$ ($\pi = 0.15$).
- Path 2 ($\text{corpA} \to \text{shellE} \to \text{shellC}$): $T^*_{\min}((0.60, 0.20), (0.90, 0.05)) = (0.60, 0.20)$ ($\pi = 0.20$).
- Supremum $\sqcup^{L^*}$: $(0.70, 0.15)$ ($\pi = 0.15$). Because $T^*_{\min}$ is non-penalizing, this is strictly stronger in $\le_{L^*}$ than the $T^*_{\text{prod}}$ result $(0.595, 0.1925, 0.2125)$.

**Exercise 5.2 (Qualified Number Restrictions and Duality)**
From Worked Example 5.2, the $T^*_{\text{prod}}$ values are $t_B = (0.72, 0.145)$, $t_C = (0.45, 0.32)$, $t_F = (0.17, 0.73)$, with negations $N^*(t_B) = (0.145, 0.72)$, $N^*(t_C) = (0.32, 0.45)$, $N^*(t_F) = (0.73, 0.17)$. For $n = 1$, we evaluate joins over 2-element subsets:
- $\{B, C\} \mapsto (0.32, 0.45)$; $\{B, F\} \mapsto (0.73, 0.17)$; $\{C, F\} \mapsto (0.73, 0.17)$.
Taking the meet $\sqcap^{L^*}$ gives $(0.32, 0.45) = N^*((0.45, 0.32)) = N^*((\ge 2\,\text{transfersTo}.\text{HighRiskEntity})^{\mathcal{I}}(\text{corpA}))$.

**Exercise 5.3 (IF-Datatype Design)**
Define over $[300, 850]$:
$$\mu(v) = \begin{cases} 1, & v \le 550, \\ \frac{660 - v}{110}, & 550 < v < 660, \\ 0, & v \ge 660, \end{cases} \qquad \nu(v) = \begin{cases} 0, & v \le 580, \\ \frac{v - 580}{120}, & 580 < v < 700, \\ 1, & v \ge 700. \end{cases}$$
At $v = 620$: $\mu(620) = \frac{40}{110} \approx 0.364$, $\nu(620) = \frac{40}{120} \approx 0.333$, and $\mu + \nu \approx 0.697 \le 1$ ($\pi \approx 0.303$).

**Exercise 5.4 (Properties of IF Linguistic Modifiers)**
For $(\mu, \nu) \in L^*$, $\mu \in [0, 1] \implies \mu^2 \le \mu \le \sqrt{\mu}$, and $1 - \nu \in [0, 1] \implies (1 - \nu)^2 \le 1 - \nu \le \sqrt{1 - \nu} \implies 1 - (1 - \nu)^2 \ge \nu \ge 1 - \sqrt{1 - \nu}$. Hence $m_{\text{very}}(\mu, \nu) \le_{L^*} (\mu, \nu) \le_{L^*} m_{\text{somewhat}}(\mu, \nu)$. Moreover,
$$m_{\text{very}}(m_{\text{somewhat}}(\mu, \nu)) = \left((\sqrt{\mu})^2,\; 1 - \bigl(1 - (1 - \sqrt{1-\nu})\bigr)^2\right) = (\mu, \nu)$$
holds in general.

**Exercise 5.5 (Modeling with $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$)**
$$\Bigl\langle \text{ShellCompany} \sqcap \bigl(\exists \text{controlledBy}.m_{\text{very}}(\text{HighRiskApplicant}) \sqcup (\ge 3\,\text{transfersTo}.\text{HighRiskEntity}) \sqcup \exists \text{hasTransaction}.(\text{LargeWireAmount} \sqcap \exists \text{transfersTo}.\{\text{WatchlistEntity\_X}\})\bigr) \sqsubseteq \text{SuspiciousEntity},\; (0.85, 0.05) \Bigr\rangle.$$

**Exercise 5.6 (Inverse and Asymmetric Roles)**
Under $T^*_{\min}$, $\text{Asy}(R)$ requires $(\min(\mu_1, \mu_2), \max(\nu_1, \nu_2)) = (0, 1)$ for $R^{\mathcal{I}}(x, y) = (\mu_1, \nu_1)$ and $(R^-)^{\mathcal{I}}(x, y) = R^{\mathcal{I}}(y, x) = (\mu_2, \nu_2)$, forcing one of the two pairs to be $(0, 1)$. Under $T^*_{\L}$, $\max(0, \mu_1 + \mu_2 - 1) = 0$ and $\min(1, \nu_1 + \nu_2) = 1$ allows both $R^{\mathcal{I}}(x, y) = (0.4, 0.5)$ and $(R^-)^{\mathcal{I}}(x, y) = (0.4, 0.5)$, neither of which is $(0, 1)$.

---

### Chapter 6: Reasoning Tasks and Tableau Algorithms

**Exercise 6.1 (BIFB & Reductions)**
Since $\mathcal{K}$ is consistent, it has at least one model $\mathcal{I}_0 \models \mathcal{K}$, so $\inf_{\mathcal{I} \models \mathcal{K}} \mu_C^{\mathcal{I}}(a^{\mathcal{I}}) \le \mu_C^{\mathcal{I}_0}(a^{\mathcal{I}_0}) \le \sup_{\mathcal{I} \models \mathcal{K}} \mu_C^{\mathcal{I}}(a^{\mathcal{I}})$ and $\sup_{\mathcal{I} \models \mathcal{K}} \nu_C^{\mathcal{I}}(a^{\mathcal{I}}) \ge \nu_C^{\mathcal{I}_0}(a^{\mathcal{I}_0}) \ge \inf_{\mathcal{I} \models \mathcal{K}} \nu_C^{\mathcal{I}}(a^{\mathcal{I}})$, proving $\text{glb}(\mathcal{K}, C(a)) \le_{L^*} \text{lub}(\mathcal{K}, C(a))$. Example: $\mathcal{T} = \emptyset$, $\mathcal{A} = \{\langle C(a) \succeq (0.4, 0.4) \rangle, \langle C(a) \preceq (0.7, 0.2) \rangle\}$.

**Exercise 6.2 (NNF Transformation)**
- Concept: $(\forall R.(\neg A \sqcup B)) \sqcap (\exists S.(C \sqcup D))$.
- IF-GCI: $\langle (A \sqcup \exists R.\neg B) \sqcup \forall S.\neg C,\; (0.70, 0.15) \rangle$.

**Exercise 6.3 (Tableau Trace)**
Adding $\langle \text{UrgentICUAdmission}(\text{patient\_alex}) \preceq (0.80, 0.10) \rangle$ introduces $u^\mu \le 0.80$ and $u^\nu \ge 0.10$.
- **Zadeh:** From Example 6.4, the completion forest forces $u^\mu \ge 0.90$ and $u^\nu \le 0.05$, causing a bound-contradiction clash ($0.90 \le u^\mu \le 0.80$ and $0.10 \le u^\nu \le 0.05$). **Inconsistent.**
- **Łukasiewicz:** From Example 6.4, $\text{glb}_{\L} = (0.45, 0.50)$, and $(0.45, 0.50) \le_{L^*} (0.80, 0.10)$ ($0.45 \le 0.80$ and $0.50 \ge 0.10$), so setting $u = (0.45, 0.50)$ is feasible. **Consistent.**

**Exercise 6.4 (Blocking with Cyclic TBoxes)**
- $v_a$ is initialized with $\mathcal{L}(v_a) = \{A\}$, then receives $G = \neg A \sqcup \exists R.A$, $\neg A$, and $\exists R.A$.
- The $\exists$-rule generates $v_1$ with edge $(v_a, v_1)$ and $\mathcal{L}(v_1) = \{A\}$. Applying $\sqsubseteq$ and $\sqcup$ at $v_1$ yields $\mathcal{L}(v_1) = \{A, G, \neg A, \exists R.A\}$.
- The $\exists$-rule at $v_1$ generates $v_2$ with edge $(v_1, v_2)$, which expands to $\mathcal{L}(v_2) = \{A, G, \neg A, \exists R.A\} = \mathcal{L}(v_1)$. Thus $v_2$ is directly blocked by $v_1$.
- Final completion forest has **3 nodes** ($v_a, v_1, v_2$).

**Exercise 6.5 (MILP Linearization)**
With binary variables $\delta_1, \delta_2 \in \{0, 1\}$ and lattice bounds $0 \le x^\mu, x^\nu, y^\mu, y^\nu, z^\mu, z^\nu \le 1$, $x^\mu + x^\nu \le 1$, $y^\mu + y^\nu \le 1$, $z^\mu + z^\nu \le 1$:
- $z^\mu = \min(x^\mu, y^\mu)$: $z^\mu \le x^\mu$, $z^\mu \le y^\mu$, $z^\mu \ge x^\mu - (1 - \delta_1)$, $z^\mu \ge y^\mu - \delta_1$.
- $z^\nu = \max(x^\nu, y^\nu)$: $z^\nu \ge x^\nu$, $z^\nu \ge y^\nu$, $z^\nu \le x^\nu + (1 - \delta_2)$, $z^\nu \le y^\nu + \delta_2$.
- Threshold $z \ge_{L^*} (0.60, 0.20)$: $z^\mu \ge 0.60$, $z^\nu \le 0.20$.

**Exercise 6.6 (Łukasiewicz BIFB Calculation)**
With $a^\mu \ge 0.95, a^\nu \le 0.02$, $e^\mu \ge 0.90, e^\nu \le 0.05$, and $r^\mu \ge 0.90, r^\nu \le 0.05$:
1. $T^*_{\L}(r, e) \ge_{L^*} (\max(0, 0.90 + 0.90 - 1), \min(1, 0.05 + 0.05)) = (0.80, 0.10)$.
2. $w = T^*_{\L}(a, T^*_{\L}(r, e)) \ge_{L^*} (\max(0, 0.95 + 0.80 - 1), \min(1, 0.02 + 0.10)) = (0.75, 0.12)$.
3. GCI 1: $d^\mu \ge 0.85 - 0.12 = 0.73$, and $d^\mu + d^\nu \le 1 \implies d^\nu \le 0.27$ (tighter than $1.05 - 0.75 = 0.30$).
4. GCI 2: $u^\mu \ge 0.90 - 0.27 = 0.63$, and $u^\nu \le 1.05 - 0.73 = 0.32$ ($0.63 + 0.32 = 0.95 \le 1$).
Thus $\text{glb}_{\L}(\mathcal{K}_{\text{ICU}}, \text{UrgentICUAdmission}(\text{patient\_alex})) = (0.63, 0.32)$ ($\pi = 0.05$), still attenuated relative to $\text{glb}_Z = (0.90, 0.05)$.

---

### Chapter 7: Complexity and Optimization

**Exercise 7.1 (Complexity Classification)**
Without cycles, concept unfolding terminates at depth bounded by the size of the TBox, allowing a $\text{PSpace}$ trace algorithm to explore one branch at a time. A cyclic GCI $\langle \text{ChronicPatient} \sqsubseteq \exists \text{hasFollowUp}.\text{ChronicPatient}, (0.90, 0.05) \rangle$ can generate arbitrarily long chains of fresh existential witnesses, so termination requires subset blocking at depth up to $2^{|\mathcal{T}|}$, shifting worst-case complexity to $\text{ExpTime}$-complete.

**Exercise 7.2 (TBox Absorption)**
1. Absorbed into `Sepsis` under Zadeh semantics:
   $$\langle \text{Sepsis} \sqsubseteq \neg \text{Hypotension} \sqcup \forall \text{hasLab}.\neg\text{HighLactate} \sqcup \text{SepticShock},\; (0.90, 0.02) \rangle.$$
2. By Proposition 7.1, the absorbed axiom has the exact same models as the original GCI. When `Sepsis` is not asserted at a node $x$, `Sepsis` can take $(0, 1)$, under which $I^*_{KD}((0, 1), \text{RHS}) = (1, 0) \ge_{L^*} (0.90, 0.02)$ holds vacuously—so lazy unfolding is sound.

**Exercise 7.3 (Backjumping with IIS)**
The IIS of the failed first branch involves $\{2, 5\}$ and that of the alternative branch also involves $\{2, 5\}$, so after Choice 5 is exhausted, $\mathcal{D}_{\text{clash}} = \{2\}$. The reasoner **backjumps directly to Choice 2**, skipping Choice 4 and Choice 3.

**Exercise 7.4 ($\alpha$-$\beta$ Cut Discretization)**
Degree vocabulary: $\Lambda_{\mathcal{K}} = \{0, 0.10, 0.15, 0.20, 0.25, 0.30, 0.70, 0.75, 0.80, 0.85, 0.90, 1\}$. From $\langle A(a) \succeq (0.75, 0.15) \rangle$ and $\langle A \sqsubseteq B, (0.80, 0.10) \rangle$, $\nu_A(a) \le 0.15 < 0.80$ forces $\mu_B(a) \ge 0.80$, and $\mu_A(a) \ge 0.75 > 0.10$ forces $\nu_B(a) \le 0.10$. The third axiom imposes no additional bound on $B(a)$ because $C(a)$ can be $(0, 1)$.

**Exercise 7.5 ($\mathcal{IF}$-$\mathcal{EL}^{++}$ Completion Trace)**
Normalize into:
1. $\langle \text{AcuteAsthma} \sqsubseteq \text{Asthma}, (0.95, 0.00) \rangle$ and $\langle \text{AcuteAsthma} \sqsubseteq \exists \text{hasSymptom}.\text{Wheezing}, (0.95, 0.00) \rangle$.
2. $\langle \exists \text{hasSymptom}.\text{Wheezing} \sqsubseteq X, (1.00, 0.00) \rangle$ and $\langle \text{Asthma} \sqcap X \sqsubseteq \text{AirwayObstruction}, (0.85, 0.05) \rangle$.
Tracing CR1, CR3, CR4, and CR2 yields $(\text{AirwayObstruction}, (0.85, 0.05)) \in S(\text{AcuteAsthma})$.

**Exercise 7.6 ($\mathcal{IF}$-$\text{DL-Lite}$ SQL Rewriting)**
Adding `Influenza` $\sqsubseteq$ `ViralPneumonia` $(0.85, 0.05)$ $\sqsubseteq$ `RespiratoryInfection` $(1.00, 0.00)$ at threshold $\succeq (0.75, 0.10)$ adds a third `UNION` branch:
```sql
SELECT patient_id, LEAST(0.95, mu) AS mu, nu
FROM DIAGNOSIS_COVID19
WHERE mu >= 0.75 AND nu <= 0.10
UNION
SELECT patient_id, mu, nu
FROM LAB_BACT_PNEUMONIA
WHERE mu >= 0.75 AND nu <= 0.10
UNION
SELECT patient_id, LEAST(0.85, mu) AS mu, GREATEST(0.05, nu) AS nu
FROM LAB_INFLUENZA
WHERE mu >= 0.75 AND nu <= 0.10;
```

---

### Chapter 8: Forward Chaining and Materialization-Based Reasoning

**Exercise 8.1 (Horn Restrictions)**
Disjunction $\sqcup$ on the right-hand side of a GCI introduces **indeterministic branching**: knowing $x \in \text{Substation}$ does not determine whether $x \in \text{PrimaryNode}$ or $x \in \text{BackupNode}$, so there is no single minimal Herbrand $L^*$-model (only a set of disjunctive models). A deterministic $T_{\mathcal{P}}$ operator can only compute a unique least fixpoint when every rule derives a definite conjunction/atom head.

**Exercise 8.2 ($\mathcal{IF}$-RL to $\mathcal{IF}$-Datalog Translation)**
1. $\text{VulnerableAsset}(x) \leftarrow \text{Firewall}(x) \wedge \text{monitors}(x, y) \wedge \text{ExposedPort}(y) \quad [(0.85, 0.05)]$
2. $\text{trustedLink}(x, z) \leftarrow \text{trustedLink}(x, y) \wedge \text{trustedLink}(y, z) \quad [(0.90, 0.05)]$
3. $\text{AtRiskNode}(y) \leftarrow \text{CompromisedNode}(x) \wedge \text{connectedTo}(x, y) \quad [(0.75, 0.10)]$

**Exercise 8.4 (Semi-Naive Fixpoint Trace)**
- **Iteration 0:** $\Delta D_0 = \{ A(a) \mapsto (0.60, 0.20),\; R(a,b) \mapsto (0.90, 0.05),\; B(a) \mapsto (0.80, 0.10) \}$.
- **Iteration 1:**
  - $r_1$ fires on $A(a) \wedge R(a,b)$: $T^*_{\min}((0.90, 0.05), (0.60, 0.20), (0.90, 0.05)) = (0.60, 0.20)$, so $A(b) \mapsto (0.60, 0.20)$.
  - $r_2$ fires on $B(a)$: $T^*_{\min}((0.95, 0.00), (0.80, 0.10)) = (0.80, 0.10)$. Since $(0.80, 0.10) >_{L^*} (0.60, 0.20)$, $A(a)$ improves!
  - $\Delta D_1 = \{ A(b) \mapsto (0.60, 0.20),\; A(a) \mapsto (0.80, 0.10) \}$.
- **Iteration 2:**
  - $r_1$ fires on the improved $A(a) \in \Delta D_1$ with $R(a,b)$: $T^*_{\min}((0.90, 0.05), (0.80, 0.10), (0.90, 0.05)) = (0.80, 0.10) >_{L^*} (0.60, 0.20)$.
  - $\Delta D_2 = \{ A(b) \mapsto (0.80, 0.10) \}$.
- **Iteration 3:** No further improvements ($\Delta D_3 = \emptyset$); fixpoint reached.

**Exercise 8.5 (Stratification Check)**
The program is **not stratifiable**: $P$ depends negatively on $R$, $R$ depends positively on $S$, and $S$ depends positively on $P$, forming the negative cycle $P \xleftarrow{-} R \xleftarrow{+} S \xleftarrow{+} P$.

---

### Chapter 9: Real-World Applications and Case Studies

*(Note: Chapter 9's capstone case-study exercises are open-ended design and implementation projects; refer to the engineering blueprints in Chapter 9.)*

---

[← Previous: Chapter 9](./chapter-09-real-world-applications-and-case-studies.md) | [Table of Contents](./README.md)
