# Chapter 4: Syntax and Semantics of $\mathcal{IF}$-$\mathcal{ALC}$

## Learning Objectives

By the end of this chapter, you will be able to:

1. **Formulate** well-formed $\mathcal{IF}$-$\mathcal{ALC}$ concept descriptions, intuitionistic fuzzy TBox axioms (general concept inclusions and equivalences), and intuitionistic fuzzy ABox assertions over a signature $\Sigma = (N_C, N_R, N_I)$.
2. **Define** an intuitionistic fuzzy interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ mapping concepts and roles into the complete lattice $(L^*, \le_{L^*})$ and **evaluate** complex concepts under an IF logic tuple $(T^*, S^*, N^*, I^*)$.
3. **Verify** satisfaction of IF-TBox and IF-ABox axioms and determine whether an interpretation is a model of an $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$.
4. **Prove** well-definedness of semantic evaluation in $L^*$, De Morgan and quantifier duality laws, and the exact embedding of crisp $\mathcal{ALC}$ and fuzzy $f$-$\mathcal{ALC}$ as zero-hesitation special cases.
5. **Model** real-world uncertainty—combining positive evidence $\mu$, negative evidence $\nu$, and epistemic hesitation $\pi$—in a clinical triage and differential diagnosis ontology.

---

## 4.1 Motivation: Beyond Single-Degree Truth in Description Logics

In Chapter 3, we saw how fuzzy $\mathcal{ALC}$ ($f$-$\mathcal{ALC}$) replaces the Boolean truth set $\{0, 1\}$ with the unit interval $[0, 1]$, allowing graded membership such as $\text{HighFever}^{\mathcal{I}}(p) = 0.7$. However, a single number $\mu \in [0, 1]$ forces the degree of non-membership to be fixed at $1 - \mu$. In many knowledge-representation settings, this assumption conflates **evidence against** a proposition with **lack of evidence**.

Consider a clinical triage setting during an infectious disease outbreak:
- A patient `patient_p1` has a positive rapid antigen test for COVID-19 ($\mu = 0.65$), mild contradictory clinical signs ($\nu = 0.15$), and a pending confirmatory PCR assay ($\pi = 0.20$).
- In $f$-$\mathcal{ALC}$, recording $\mu = 0.65$ would force $\nu = 0.35$, erasing the distinction between *active disconfirming evidence* and *untested/pending diagnostics*.

By grounding $\mathcal{ALC}$ in the intuitionistic fuzzy lattice $L^* = \{(\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1\}$ from Chapter 1, **Intuitionistic Fuzzy $\mathcal{ALC}$ ($\mathcal{IF}$-$\mathcal{ALC}$)** separates support ($\mu$), refutation ($\nu$), and hesitation ($\pi = 1 - \mu - \nu$) at the level of both individuals and terminological axioms.

---

## 4.2 Syntax of $\mathcal{IF}$-$\mathcal{ALC}$

We retain the classical description logic signature $\Sigma = (N_C, N_R, N_I)$ from Chapter 2, consisting of mutually disjoint sets of **concept names** $N_C$, **role names** $N_R$, and **individual names** $N_I$.

**Definition 4.1 (Syntax of $\mathcal{IF}$-$\mathcal{ALC}$ Concept Descriptions).**
Let $\Sigma = (N_C, N_R, N_I)$ be a signature. The set of $\mathcal{IF}$-$\mathcal{ALC}$ **concept descriptions** (or simply **concepts**) is defined inductively by the following grammar:
$$C, D ::= \top \mid \bot \mid A \mid \neg C \mid C \sqcap D \mid C \sqcup D \mid \exists R.C \mid \forall R.C$$
where $A \in N_C$ is an atomic concept name, $R \in N_R$ is an atomic role name, $\top$ is the top concept, $\bot$ is the bottom concept, and $C, D$ are arbitrary $\mathcal{IF}$-$\mathcal{ALC}$ concepts.

Notice that the *concept-level* grammar of $\mathcal{IF}$-$\mathcal{ALC}$ is identical to that of crisp $\mathcal{ALC}$ and $f$-$\mathcal{ALC}$: intuitionistic fuzzy degrees do not appear inside concept expressions themselves, but rather as **axiom-level** annotations and thresholds in the knowledge base.

**Definition 4.2 (Syntax of $\mathcal{IF}$-$\mathcal{ALC}$ Knowledge Base).**
An $\mathcal{IF}$-$\mathcal{ALC}$ **knowledge base** is a pair $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, where:

1. **IF-TBox ($\mathcal{T}$):** A finite set of intuitionistic fuzzy terminological axioms of the form:
   - **IF General Concept Inclusion (IF-GCI):** $\langle C \sqsubseteq D, (\mu, \nu) \rangle$, where $C, D$ are $\mathcal{IF}$-$\mathcal{ALC}$ concepts and $(\mu, \nu) \in L^*$.
   - **IF Concept Equivalence:** $\langle C \equiv D, (\mu, \nu) \rangle$, where $C, D$ are $\mathcal{IF}$-$\mathcal{ALC}$ concepts and $(\mu, \nu) \in L^*$.

2. **IF-ABox ($\mathcal{A}$):** A finite set of intuitionistic fuzzy assertional axioms of the form:
   - **IF Concept Assertions:** $\langle C(a) \succeq (\mu, \nu) \rangle$ or $\langle C(a) \preceq (\mu, \nu) \rangle$, where $C$ is an $\mathcal{IF}$-$\mathcal{ALC}$ concept, $a \in N_I$, and $(\mu, \nu) \in L^*$.
   - **IF Role Assertions:** $\langle R(a, b) \succeq (\mu, \nu) \rangle$ or $\langle R(a, b) \preceq (\mu, \nu) \rangle$, where $R \in N_R$, $a, b \in N_I$, and $(\mu, \nu) \in L^*$.

Here $\succeq$ and $\preceq$ denote syntactic inequality symbols corresponding to the lattice partial order $\ge_{L^*}$ and $\le_{L^*}$ on $L^*$. When $(\mu, \nu) = 1_{L^*} = (1, 0)$, an IF-GCI $\langle C \sqsubseteq D, (1, 0) \rangle$ represents a crisp (fully certain) inclusion.

### Worked Example 4.1: Clinical Triage Knowledge Base Syntax

Let $\Sigma = (N_C, N_R, N_I)$ be a clinical triage signature with:
- $N_C = \{\text{ViralPneumonia}, \text{BacterialPneumonia}, \text{COVID19}, \text{HighFever}, \text{DryCough}, \text{GroundGlassOpacity}\}$
- $N_R = \{\text{hasSymptom}, \text{hasLabFinding}\}$
- $N_I = \{\text{patient\_p1}, \text{patient\_p2}, \text{sym\_fever}, \text{sym\_cough}, \text{finding\_ggo}\}$

We formulate an $\mathcal{IF}$-$\mathcal{ALC}$ knowledge base $\mathcal{K}_{\text{triage}} = (\mathcal{T}_{\text{triage}}, \mathcal{A}_{\text{triage}})$:

- **IF-TBox $\mathcal{T}_{\text{triage}}$:**
  1. $\langle \text{COVID19} \sqsubseteq \text{ViralPneumonia},\; (0.95, 0.00) \rangle$ (COVID-19 is a viral pneumonia with near-certainty and zero counter-evidence).
  2. $\langle \text{COVID19} \sqsubseteq \exists \text{hasSymptom}.\text{HighFever} \sqcap \exists \text{hasLabFinding}.\text{GroundGlassOpacity},\; (0.60, 0.15) \rangle$ (clinical presentation has moderate support, some atypical afebrile cases $\nu = 0.15$, and remaining diagnostic uncertainty $\pi = 0.25$).
  3. $\langle \text{ViralPneumonia} \sqcap \text{BacterialPneumonia} \sqsubseteq \bot,\; (0.70, 0.20) \rangle$ (usually distinct, though co-infection occurs with $\nu = 0.20$).

- **IF-ABox $\mathcal{A}_{\text{triage}}$:**
  1. $\langle \text{COVID19}(\text{patient\_p1}) \succeq (0.60, 0.20) \rangle$
  2. $\langle \text{BacterialPneumonia}(\text{patient\_p1}) \preceq (0.25, 0.55) \rangle$
  3. $\langle \text{hasSymptom}(\text{patient\_p1}, \text{sym\_fever}) \succeq (0.85, 0.10) \rangle$
  4. $\langle \text{hasLabFinding}(\text{patient\_p1}, \text{finding\_ggo}) \succeq (0.70, 0.15) \rangle$

---

## 4.3 Intuitionistic Fuzzy Interpretations and Semantic Evaluation

To interpret $\mathcal{IF}$-$\mathcal{ALC}$ concepts, we generalize $f$-$\mathcal{ALC}$ interpretations from $[0, 1]$ to the intuitionistic fuzzy lattice $L^*$.

**Definition 4.3 (Intuitionistic Fuzzy Interpretation).**
An **intuitionistic fuzzy interpretation** (IF-interpretation) over a signature $\Sigma = (N_C, N_R, N_I)$ is a pair $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$, where:
1. $\Delta^{\mathcal{I}}$ is a non-empty set called the **domain** of $\mathcal{I}$.
2. $\cdot^{\mathcal{I}}$ is an **interpretation function** mapping:
   - Each individual name $a \in N_I$ to an element $a^{\mathcal{I}} \in \Delta^{\mathcal{I}}$.
   - Each atomic concept $A \in N_C$ to a function $A^{\mathcal{I}} : \Delta^{\mathcal{I}} \to L^*$, written componentwise as
     $$A^{\mathcal{I}}(x) = \bigl(\mu_A^{\mathcal{I}}(x),\; \nu_A^{\mathcal{I}}(x)\bigr) \in L^*,$$
     with hesitation $\pi_A^{\mathcal{I}}(x) = 1 - \mu_A^{\mathcal{I}}(x) - \nu_A^{\mathcal{I}}(x)$.
   - Each atomic role $R \in N_R$ to a function $R^{\mathcal{I}} : \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}} \to L^*$, written componentwise as
     $$R^{\mathcal{I}}(x, y) = \bigl(\mu_R^{\mathcal{I}}(x, y),\; \nu_R^{\mathcal{I}}(x, y)\bigr) \in L^*,$$
     with hesitation $\pi_R^{\mathcal{I}}(x, y) = 1 - \mu_R^{\mathcal{I}}(x, y) - \nu_R^{\mathcal{I}}(x, y)$.

To evaluate compound concepts, we fix an **IF logic tuple** $(T^*, S^*, N^*, I^*)$ as defined in Chapter 1, where $T^*$ is an IF $t$-norm, $S^*$ is an IF $t$-conorm, $N^*$ is an IF negation (typically standard negation $N^*_s(\mu, \nu) = (\nu, \mu)$), and $I^*$ is an IF implication. Recall from Chapter 1 that $(L^*, \le_{L^*})$ is a complete lattice, so for any non-empty family $\{(\mu_y, \nu_y)\}_{y \in \Delta^{\mathcal{I}}} \subseteq L^*$, the infinite join and meet are given by:
$$\bigsqcup_{y \in \Delta^{\mathcal{I}}}^{L^*} (\mu_y, \nu_y) = \left(\sup_{y \in \Delta^{\mathcal{I}}} \mu_y,\; \inf_{y \in \Delta^{\mathcal{I}}} \nu_y\right), \qquad \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} (\mu_y, \nu_y) = \left(\inf_{y \in \Delta^{\mathcal{I}}} \mu_y,\; \sup_{y \in \Delta^{\mathcal{I}}} \nu_y\right).$$

**Definition 4.4 (Semantic Evaluation of Complex Concepts).**
Given an IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ and an IF logic tuple $(T^*, S^*, N^*, I^*)$, the interpretation function $\cdot^{\mathcal{I}}$ is extended inductively to all $\mathcal{IF}$-$\mathcal{ALC}$ concepts $C, D : \Delta^{\mathcal{I}} \to L^*$ for every $x \in \Delta^{\mathcal{I}}$ as follows:
$$\begin{aligned}
\top^{\mathcal{I}}(x) &= 1_{L^*} = (1, 0), \\
\bot^{\mathcal{I}}(x) &= 0_{L^*} = (0, 1), \\
(\neg C)^{\mathcal{I}}(x) &= N^*\bigl(C^{\mathcal{I}}(x)\bigr), \\
(C \sqcap D)^{\mathcal{I}}(x) &= T^*\bigl(C^{\mathcal{I}}(x),\, D^{\mathcal{I}}(x)\bigr), \\
(C \sqcup D)^{\mathcal{I}}(x) &= S^*\bigl(C^{\mathcal{I}}(x),\, D^{\mathcal{I}}(x)\bigr), \\
(\exists R.C)^{\mathcal{I}}(x) &= \bigsqcup_{y \in \Delta^{\mathcal{I}}}^{L^*} T^*\bigl(R^{\mathcal{I}}(x, y),\, C^{\mathcal{I}}(y)\bigr), \\
(\forall R.C)^{\mathcal{I}}(x) &= \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} I^*\bigl(R^{\mathcal{I}}(x, y),\, C^{\mathcal{I}}(y)\bigr).
\end{aligned}$$

Two concrete IF logic tuples are especially important in practice:
- **Zadeh IF logic** $(T^*_Z, S^*_Z, N^*_s, I^*_{KD})$:
  - $T^*_Z((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\min(\mu_1,\mu_2),\, \max(\nu_1,\nu_2))$
  - $S^*_Z((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\max(\mu_1,\mu_2),\, \min(\nu_1,\nu_2))$
  - $N^*_s(\mu,\nu) = (\nu,\mu)$
  - $I^*_{KD}((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\max(\nu_1,\mu_2),\, \min(\mu_1,\nu_2))$ (Kleene–Dienes IF implication).
- **Łukasiewicz IF logic** $(T^*_{\L}, S^*_{\L}, N^*_s, I^*_{\L})$:
  - $T^*_{\L}((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\max(0, \mu_1+\mu_2-1),\, \min(1, \nu_1+\nu_2))$
  - $S^*_{\L}((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\min(1, \mu_1+\mu_2),\, \max(0, \nu_1+\nu_2-1))$
  - $N^*_s(\mu,\nu) = (\nu,\mu)$
  - $I^*_{\L}((\mu_1,\nu_1), (\mu_2,\nu_2)) = (\min(1, \nu_1+\mu_2),\, \max(0, \mu_1+\nu_2-1))$.

The following diagram illustrates the semantic evaluation pipeline for existential and universal restrictions over $L^*$:

```mermaid
flowchart LR
    X["Individual x ∈ Δ^I"] --> Y["Each y ∈ Δ^I"]
    Y --> R["Role degree R^I(x, y) = (μ_R, ν_R)"]
    Y --> C["Concept degree C^I(y) = (μ_C, ν_C)"]
    R --> T["T*(R^I(x,y), C^I(y))"]
    C --> T
    R --> I["I*(R^I(x,y), C^I(y))"]
    C --> I
    T --> EX["⊔_{y∈Δ^I}^{L*} = (sup μ, inf ν) = (∃R.C)^I(x)"]
    I --> FA["⊓_{y∈Δ^I}^{L*} = (inf μ, sup ν) = (∀R.C)^I(x)"]
```

### Worked Example 4.2: Step-by-Step Evaluation in the Clinical Triage Ontology

Define a candidate IF-interpretation $\mathcal{I}_{\text{clin}} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ (used here to illustrate concept evaluation; we will test which axioms of $\mathcal{K}_{\text{triage}}$ it satisfies in Worked Example 4.3 and Exercise 3) with domain $\Delta^{\mathcal{I}} = \{p_1, p_2, s_1, s_2, f_1\}$ mapping `patient_p1` $\mapsto p_1$, `patient_p2` $\mapsto p_2$, `sym_fever` $\mapsto s_1$, `sym_cough` $\mapsto s_2$, `finding_ggo` $\mapsto f_1$.

Let the atomic concept and role assignments be:

| Element / Pair | Atomic Concept or Role | $(\mu, \nu)$ | Hesitation $\pi = 1 - \mu - \nu$ | Clinical Meaning |
| :--- | :--- | :---: | :---: | :--- |
| $p_1$ | `ViralPneumonia` | $(0.75, 0.10)$ | $0.15$ | Strong viral clinical picture |
| $p_1$ | `BacterialPneumonia` | $(0.20, 0.60)$ | $0.20$ | Normal WBC/procalcitonin argues against |
| $p_1$ | `COVID19` | $(0.65, 0.15)$ | $0.20$ | Positive rapid antigen; PCR pending |
| $p_2$ | `COVID19` | $(0.10, 0.80)$ | $0.10$ | Negative antigen & low exposure |
| $(p_1, s_1)$ | `hasSymptom` | $(0.90, 0.05)$ | $0.05$ | Measured fever $39.1^\circ\text{C}$ |
| $(p_1, s_2)$ | `hasSymptom` | $(0.70, 0.10)$ | $0.20$ | Intermittent dry cough |
| $(p_1, f_1)$ | `hasLabFinding` | $(0.75, 0.10)$ | $0.15$ | Preliminary chest CT report |
| $(p_2, s_1)$ | `hasSymptom` | $(0.40, 0.45)$ | $0.15$ | Borderline subfebrile temperature |
| $(p_2, f_1)$ | `hasLabFinding` | $(0.15, 0.70)$ | $0.15$ | Mostly clear lung fields |
| $s_1$ | `HighFever` | $(0.85, 0.05)$ | $0.10$ | Meets clinical high-fever threshold |
| $s_2$ | `HighFever` | $(0.10, 0.85)$ | $0.05$ | Cough is not fever |
| $f_1$ | `GroundGlassOpacity` | $(0.60, 0.15)$ | $0.25$ | Pending senior radiologist sign-off |

All unlisted pairs $(x, y)$ for `hasSymptom` and `hasLabFinding` and all unlisted individuals for concepts have degree $(0, 1)$.

The graph below depicts the portion of $\mathcal{I}_{\text{clin}}$ around $p_1$ and $p_2$:

```mermaid
graph LR
    P1["p1: COVID19 (0.65, 0.15, π=0.20)<br/>Viral (0.75, 0.10, π=0.15)<br/>Bacterial (0.20, 0.60, π=0.20)"]
    P2["p2: COVID19 (0.10, 0.80, π=0.10)"]
    S1["s1: HighFever (0.85, 0.05, π=0.10)"]
    S2["s2: HighFever (0.10, 0.85, π=0.05)"]
    F1["f1: GGO (0.60, 0.15, π=0.25)"]

    P1 -->|"hasSymptom (0.90, 0.05, π=0.05)"| S1
    P1 -->|"hasSymptom (0.70, 0.10, π=0.20)"| S2
    P1 -->|"hasLabFinding (0.75, 0.10, π=0.15)"| F1
    P2 -->|"hasSymptom (0.40, 0.45, π=0.15)"| S1
    P2 -->|"hasLabFinding (0.15, 0.70, π=0.15)"| F1
```

Now we compute compound concept evaluations for $p_1$:

1. **Negation ($\neg$):** Under $N^*_s$,
   $$(\neg \text{BacterialPneumonia})^{\mathcal{I}_{\text{clin}}}(p_1) = N^*_s(0.20, 0.60) = (0.60, 0.20), \quad \pi = 0.20.$$
   Notice that hesitation $\pi = 0.20$ is preserved under $N^*_s$.

2. **Conjunction ($\sqcap$):** Evaluating $(\text{ViralPneumonia} \sqcap \text{COVID19})^{\mathcal{I}_{\text{clin}}}(p_1)$:
   - *Under Zadeh $T^*_Z$:*
     $$(\min(0.75, 0.65),\; \max(0.10, 0.15)) = (0.65, 0.15), \quad \pi = 0.20.$$
   - *Under Łukasiewicz $T^*_{\L}$:*
     $$(\max(0, 0.75 + 0.65 - 1),\; \min(1, 0.10 + 0.15)) = (0.40, 0.25), \quad \pi = 0.35.$$

3. **Disjunction ($\sqcup$):** Evaluating $(\text{ViralPneumonia} \sqcup \text{BacterialPneumonia})^{\mathcal{I}_{\text{clin}}}(p_1)$:
   - *Under Zadeh $S^*_Z$:*
     $$(\max(0.75, 0.20),\; \min(0.10, 0.60)) = (0.75, 0.10), \quad \pi = 0.15.$$
   - *Under Łukasiewicz $S^*_{\L}$:*
     $$(\min(1, 0.75 + 0.20),\; \max(0, 0.10 + 0.60 - 1)) = (0.95, 0.00), \quad \pi = 0.05.$$

4. **Existential Restriction ($\exists$):** Evaluating $(\exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1)$ under $T^*_Z$:
   - For $y = s_1$: $T^*_Z((0.90, 0.05), (0.85, 0.05)) = (\min(0.90, 0.85), \max(0.05, 0.05)) = (0.85, 0.05)$.
   - For $y = s_2$: $T^*_Z((0.70, 0.10), (0.10, 0.85)) = (\min(0.70, 0.10), \max(0.10, 0.85)) = (0.10, 0.85)$.
   - For $y \in \{p_1, p_2, f_1\}$: $T^*_Z((0, 1), \text{HighFever}^{\mathcal{I}}(y)) = (0, 1)$.
   - Taking the lattice join $\bigsqcup_{y \in \Delta^{\mathcal{I}}}^{L^*}$:
     $$(\exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1) = (\max(0.85, 0.10, 0),\; \min(0.05, 0.85, 1)) = (0.85, 0.05), \quad \pi = 0.10.$$

5. **Universal Restriction ($\forall$):** Evaluating $(\forall \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1)$ under $I^*_{KD}$:
   - For $y = s_1$: $I^*_{KD}((0.90, 0.05), (0.85, 0.05)) = (\max(0.05, 0.85), \min(0.90, 0.05)) = (0.85, 0.05)$.
   - For $y = s_2$: $I^*_{KD}((0.70, 0.10), (0.10, 0.85)) = (\max(0.10, 0.10), \min(0.70, 0.85)) = (0.10, 0.70)$.
   - For $y \in \{p_1, p_2, f_1\}$: $I^*_{KD}((0, 1), (\mu_y, \nu_y)) = (\max(1, \mu_y), \min(0, \nu_y)) = (1, 0)$.
   - Taking the lattice meet $\bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*}$:
     $$(\forall \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1) = (\min(0.85, 0.10, 1),\; \max(0.05, 0.70, 0)) = (0.10, 0.70), \quad \pi = 0.20.$$
   Clinically, because $p_1$ exhibits $s_2$ (a cough that is *not* high fever), the universal claim that *all* of $p_1$'s symptoms are high fever is strongly refuted ($\nu = 0.70$).

---

## 4.4 Satisfaction and Models of $\mathcal{IF}$-$\mathcal{ALC}$ Knowledge Bases

We now define when an IF-interpretation satisfies IF-TBox and IF-ABox axioms.

**Definition 4.5 (Satisfaction and Models).**
Let $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ be an IF-interpretation over $(T^*, S^*, N^*, I^*)$.

1. **IF-GCI Satisfaction:** $\mathcal{I}$ satisfies $\langle C \sqsubseteq D, (\mu, \nu) \rangle$, written $\mathcal{I} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$, iff for every $x \in \Delta^{\mathcal{I}}$:
   $$I^*\bigl(C^{\mathcal{I}}(x),\, D^{\mathcal{I}}(x)\bigr) \ge_{L^*} (\mu, \nu).$$

2. **IF-Equivalence Satisfaction:** $\mathcal{I}$ satisfies $\langle C \equiv D, (\mu, \nu) \rangle$, written $\mathcal{I} \models \langle C \equiv D, (\mu, \nu) \rangle$, iff $\mathcal{I} \models \langle C \sqsubseteq D, (\mu, \nu) \rangle$ and $\mathcal{I} \models \langle D \sqsubseteq C, (\mu, \nu) \rangle$, which is equivalent to requiring for every $x \in \Delta^{\mathcal{I}}$:
   $$I^*\bigl(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x)\bigr) \sqcap_{L^*} I^*\bigl(D^{\mathcal{I}}(x), C^{\mathcal{I}}(x)\bigr) \ge_{L^*} (\mu, \nu).$$
   *(Remark: Under Zadeh $T^*_Z = \sqcap_{L^*}$, this coincides with $T^*(I^*(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x)), I^*(D^{\mathcal{I}}(x), C^{\mathcal{I}}(x))) \ge_{L^*} (\mu, \nu)$; for non-minimum $t$-norms such as $T^*_{\L}$, the $T^*$-conjunctive bi-implication is a strictly stronger alternative definition.)*

3. **IF-ABox Satisfaction:**
   - $\mathcal{I} \models \langle C(a) \succeq (\mu, \nu) \rangle$ iff $C^{\mathcal{I}}(a^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$.
   - $\mathcal{I} \models \langle C(a) \preceq (\mu, \nu) \rangle$ iff $C^{\mathcal{I}}(a^{\mathcal{I}}) \le_{L^*} (\mu, \nu)$.
   - $\mathcal{I} \models \langle R(a, b) \succeq (\mu, \nu) \rangle$ iff $R^{\mathcal{I}}(a^{\mathcal{I}}, b^{\mathcal{I}}) \ge_{L^*} (\mu, \nu)$.
   - $\mathcal{I} \models \langle R(a, b) \preceq (\mu, \nu) \rangle$ iff $R^{\mathcal{I}}(a^{\mathcal{I}}, b^{\mathcal{I}}) \le_{L^*} (\mu, \nu)$.

4. **Model of a Knowledge Base:** $\mathcal{I}$ is a **model** of $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, written $\mathcal{I} \models \mathcal{K}$, iff $\mathcal{I} \models \alpha$ for every $\alpha \in \mathcal{T} \cup \mathcal{A}$. A knowledge base $\mathcal{K}$ is **satisfiable** (or **consistent**) if it admits at least one model.

### Worked Example 4.3: Verifying GCI and ABox Satisfaction

Let us test whether $\mathcal{I}_{\text{clin}}$ satisfies the IF-GCI from Example 4.1 under Zadeh IF logic $(T^*_Z, S^*_Z, N^*_s, I^*_{KD})$:
$$\alpha = \langle \text{COVID19} \sqsubseteq \exists \text{hasSymptom}.\text{HighFever} \sqcap \exists \text{hasLabFinding}.\text{GroundGlassOpacity},\; (0.60, 0.15) \rangle.$$

- **At $x = p_1$:**
  - From Example 4.2, $(\exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1) = (0.85, 0.05)$.
  - For $\exists \text{hasLabFinding}.\text{GroundGlassOpacity}$: the only $y$ with non-trivial `hasLabFinding` from $p_1$ is $f_1$, giving $T^*_Z((0.75, 0.10), (0.60, 0.15)) = (0.60, 0.15)$.
  - Conjunction RHS at $p_1$: $T^*_Z((0.85, 0.05), (0.60, 0.15)) = (0.60, 0.15)$.
  - LHS at $p_1$: $\text{COVID19}^{\mathcal{I}_{\text{clin}}}(p_1) = (0.65, 0.15)$.
  - Implication: $I^*_{KD}((0.65, 0.15), (0.60, 0.15)) = (\max(0.15, 0.60), \min(0.65, 0.15)) = (0.60, 0.15) \ge_{L^*} (0.60, 0.15)$.

- **At $x = p_2$:**
  - $(\exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_2) = T^*_Z((0.40, 0.45), (0.85, 0.05)) = (0.40, 0.45)$.
  - $(\exists \text{hasLabFinding}.\text{GroundGlassOpacity})^{\mathcal{I}_{\text{clin}}}(p_2) = T^*_Z((0.15, 0.70), (0.60, 0.15)) = (0.15, 0.70)$.
  - RHS at $p_2$: $T^*_Z((0.40, 0.45), (0.15, 0.70)) = (0.15, 0.70)$.
  - LHS at $p_2$: $\text{COVID19}^{\mathcal{I}_{\text{clin}}}(p_2) = (0.10, 0.80)$.
  - Implication: $I^*_{KD}((0.10, 0.80), (0.15, 0.70)) = (\max(0.80, 0.15), \min(0.10, 0.70)) = (0.80, 0.10) \ge_{L^*} (0.60, 0.15)$.

- **At $x \in \{s_1, s_2, f_1\}$:** $\text{COVID19}^{\mathcal{I}_{\text{clin}}}(x) = (0, 1)$, so $I^*_{KD}((0, 1), \text{RHS}(x)) = (1, 0) \ge_{L^*} (0.60, 0.15)$.

Thus $\mathcal{I}_{\text{clin}} \models \alpha$. Moreover, for the ABox assertion $\langle \text{BacterialPneumonia}(\text{patient\_p1}) \preceq (0.25, 0.55) \rangle$, we have $(0.20, 0.60) \le_{L^*} (0.25, 0.55)$ since $0.20 \le 0.25$ and $0.60 \ge 0.55$, so it is also satisfied.

---

## 4.5 Metatheoretic Properties of $\mathcal{IF}$-$\mathcal{ALC}$

We now establish three foundational results: well-definedness of concept evaluation in $L^*$, De Morgan and quantifier duality laws, and the embedding of crisp $\mathcal{ALC}$ and fuzzy $f$-$\mathcal{ALC}$.

**Proposition 4.1 (Well-Definedness in $L^*$).**
Let $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ be an IF-interpretation and $(T^*, S^*, N^*, I^*)$ be an IF logic tuple. For every $\mathcal{IF}$-$\mathcal{ALC}$ concept $C$ and every $x \in \Delta^{\mathcal{I}}$, $C^{\mathcal{I}}(x) \in L^*$; that is, $\mu_C^{\mathcal{I}}(x), \nu_C^{\mathcal{I}}(x) \in [0, 1]$ and $\mu_C^{\mathcal{I}}(x) + \nu_C^{\mathcal{I}}(x) \le 1$.

*Proof.* We proceed by structural induction on $C$.
- **Base cases:** $\top^{\mathcal{I}}(x) = (1, 0) \in L^*$ and $\bot^{\mathcal{I}}(x) = (0, 1) \in L^*$. For $A \in N_C$, $A^{\mathcal{I}}(x) \in L^*$ by Definition 4.3.
- **Inductive step:** Assume $C^{\mathcal{I}}(y), D^{\mathcal{I}}(y) \in L^*$ for all $y \in \Delta^{\mathcal{I}}$.
  - Since $N^*, T^*, S^*, I^*$ are closed on $L^*$, $(\neg C)^{\mathcal{I}}(x)$, $(C \sqcap D)^{\mathcal{I}}(x)$, and $(C \sqcup D)^{\mathcal{I}}(x)$ belong to $L^*$.
  - For $\exists R.C$, let $(\mu_y, \nu_y) = T^*(R^{\mathcal{I}}(x, y), C^{\mathcal{I}}(y)) \in L^*$ for each $y \in \Delta^{\mathcal{I}}$. For every $z \in \Delta^{\mathcal{I}}$, $\inf_{y \in \Delta^{\mathcal{I}}} \nu_y \le \nu_z \le 1 - \mu_z$, so $\mu_z \le 1 - \inf_{y \in \Delta^{\mathcal{I}}} \nu_y$. Taking the supremum over $z \in \Delta^{\mathcal{I}}$ yields $\sup_{z} \mu_z \le 1 - \inf_{y} \nu_y$, i.e., $\sup_y \mu_y + \inf_y \nu_y \le 1$. Hence $(\exists R.C)^{\mathcal{I}}(x) \in L^*$.
  - For $\forall R.C$, let $(\mu_y, \nu_y) = I^*(R^{\mathcal{I}}(x, y), C^{\mathcal{I}}(y)) \in L^*$. For every $z \in \Delta^{\mathcal{I}}$, $\inf_y \mu_y \le \mu_z \le 1 - \nu_z$, so $\nu_z \le 1 - \inf_y \mu_y$. Taking the supremum over $z$ yields $\inf_y \mu_y + \sup_z \nu_z \le 1$. Hence $(\forall R.C)^{\mathcal{I}}(x) \in L^*$. $\blacksquare$

**Theorem 4.1 (De Morgan and Quantifier Duality Laws).**
Let $(T^*, S^*, N^*_s, I^*)$ be an IF logic tuple where $N^*_s(\mu, \nu) = (\nu, \mu)$, $(T^*, S^*, N^*_s)$ satisfies the De Morgan laws $N^*_s(T^*(a, b)) = S^*(N^*_s(a), N^*_s(b))$ and $N^*_s(S^*(a, b)) = T^*(N^*_s(a), N^*_s(b))$, and $I^*(a, b) = S^*(N^*_s(a), b)$ (which holds for both Zadeh logic $(T^*_Z, S^*_Z, N^*_s, I^*_{KD})$ and Łukasiewicz logic $(T^*_{\L}, S^*_{\L}, N^*_s, I^*_{\L})$). Then for all $\mathcal{IF}$-$\mathcal{ALC}$ concepts $C, D$, role $R$, IF-interpretation $\mathcal{I}$, and $x \in \Delta^{\mathcal{I}}$:
1. $(\neg \neg C)^{\mathcal{I}}(x) = C^{\mathcal{I}}(x)$
2. $(\neg (C \sqcap D))^{\mathcal{I}}(x) = (\neg C \sqcup \neg D)^{\mathcal{I}}(x)$
3. $(\neg (C \sqcup D))^{\mathcal{I}}(x) = (\neg C \sqcap \neg D)^{\mathcal{I}}(x)$
4. $(\neg \exists R.C)^{\mathcal{I}}(x) = (\forall R.\neg C)^{\mathcal{I}}(x)$
5. $(\neg \forall R.C)^{\mathcal{I}}(x) = (\exists R.\neg C)^{\mathcal{I}}(x)$

*Proof.*
(1) $N^*_s(N^*_s(\mu, \nu)) = N^*_s(\nu, \mu) = (\mu, \nu)$.
(2) $(\neg(C \sqcap D))^{\mathcal{I}}(x) = N^*_s(T^*(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x))) = S^*(N^*_s(C^{\mathcal{I}}(x)), N^*_s(D^{\mathcal{I}}(x))) = (\neg C \sqcup \neg D)^{\mathcal{I}}(x)$.
(3) Analogous to (2) using $N^*_s(S^*(a, b)) = T^*(N^*_s(a), N^*_s(b))$.
(4) Let $(\mu_y, \nu_y) = T^*(R^{\mathcal{I}}(x, y), C^{\mathcal{I}}(y))$. Then:
$$\begin{aligned}
(\neg \exists R.C)^{\mathcal{I}}(x)
&= N^*_s\!\left(\sup_{y} \mu_y,\; \inf_{y} \nu_y\right)
= \left(\inf_{y} \nu_y,\; \sup_{y} \mu_y\right) \\
&= \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} (\nu_y, \mu_y)
= \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} N^*_s\bigl(T^*(R^{\mathcal{I}}(x, y), C^{\mathcal{I}}(y))\bigr) \\
&= \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} S^*\bigl(N^*_s(R^{\mathcal{I}}(x, y)),\, N^*_s(C^{\mathcal{I}}(y))\bigr) \\
&= \bigsqcap_{y \in \Delta^{\mathcal{I}}}^{L^*} I^*\bigl(R^{\mathcal{I}}(x, y),\, (\neg C)^{\mathcal{I}}(y)\bigr)
= (\forall R.\neg C)^{\mathcal{I}}(x).
\end{aligned}$$
(5) Replacing $C$ by $\neg C$ in (4) gives $(\neg \exists R.\neg C)^{\mathcal{I}}(x) = (\forall R.\neg\neg C)^{\mathcal{I}}(x)$, which by (1) equals $(\forall R.C)^{\mathcal{I}}(x)$. Applying $N^*_s$ to both sides and using (1) again on the left-hand side yields $(\exists R.\neg C)^{\mathcal{I}}(x) = (\neg \forall R.C)^{\mathcal{I}}(x)$. $\blacksquare$

**Proposition 4.2 (Embedding of Crisp $\mathcal{ALC}$ and Fuzzy $f$-$\mathcal{ALC}$).**
Let $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ be an IF-interpretation using $N^*_s$ and an IF logic tuple $(T^*, S^*, N^*_s, I^*)$ whose first-coordinate restriction on $\{(\mu, 1 - \mu) \mid \mu \in [0, 1]\}$ coincides with a fuzzy logic tuple $(T, S, 1 - \cdot, I)$:
1. **Fuzzy $f$-$\mathcal{ALC}$ Embedding:** If $\pi_A^{\mathcal{I}}(x) = 0$ and $\pi_R^{\mathcal{I}}(x, y) = 0$ for all $A \in N_C$, $R \in N_R$, and $x, y \in \Delta^{\mathcal{I}}$ (so every atomic value has the form $(\mu, 1 - \mu)$), then for every $\mathcal{IF}$-$\mathcal{ALC}$ concept $C$, $\pi_C^{\mathcal{I}}(x) = 0$ and $C^{\mathcal{I}}(x) = (\mu_C^f(x),\, 1 - \mu_C^f(x))$, where $\mu_C^f(x)$ is the $f$-$\mathcal{ALC}$ evaluation of $C$.
2. **Crisp $\mathcal{ALC}$ Embedding:** If in addition $\mu_A^{\mathcal{I}}(x) \in \{0, 1\}$ and $\mu_R^{\mathcal{I}}(x, y) \in \{0, 1\}$ (so every atomic value is $(1, 0)$ or $(0, 1)$), then $C^{\mathcal{I}}(x) \in \{(1, 0), (0, 1)\}$ matches classical $\mathcal{ALC}$ semantics, and $\mathcal{I} \models \langle C \sqsubseteq D, (1, 0) \rangle$ iff $\{x \mid C^{\mathcal{I}}(x) = (1, 0)\} \subseteq \{x \mid D^{\mathcal{I}}(x) = (1, 0)\}$.

*Proof.*
(1) By structural induction on $C$: the base cases $\top = (1, 0)$, $\bot = (0, 1)$, and $A \in N_C$ have $\pi = 0$. Since $N^*_s(\mu, 1-\mu) = (1-\mu, \mu)$ and $T^*, S^*, I^*$ preserve $\mu + \nu = 1$ on zero-hesitation pairs, and $\sup_y \mu_y + \inf_y (1 - \mu_y) = \sup_y \mu_y + (1 - \sup_y \mu_y) = 1$ (and similarly for $\inf_y \mu_y + \sup_y (1 - \mu_y) = 1$), every compound concept satisfies $\nu_C^{\mathcal{I}}(x) = 1 - \mu_C^{\mathcal{I}}(x)$.
(2) Restricting $\mu \in \{0, 1\}$ maps $(1, 0)$ to true and $(0, 1)$ to false. Since $T, S, 1-\cdot, I$ agree with Boolean $\land, \lor, \neg, \to$ on $\{0, 1\}$, $C^{\mathcal{I}}(x) = (1, 0)$ iff $x \in C^{\mathcal{I}_{\text{crisp}}}$, and $I^*(C^{\mathcal{I}}(x), D^{\mathcal{I}}(x)) \ge_{L^*} (1, 0)$ iff $C^{\mathcal{I}}(x) = (1, 0) \implies D^{\mathcal{I}}(x) = (1, 0)$. $\blacksquare$

---

## Chapter Summary

- **Syntax:** $\mathcal{IF}$-$\mathcal{ALC}$ preserves the concept constructors of $\mathcal{ALC}$ ($\top, \bot, A, \neg C, C \sqcap D, C \sqcup D, \exists R.C, \forall R.C$) while annotating TBox axioms $\langle C \sqsubseteq D, (\mu, \nu) \rangle$, $\langle C \equiv D, (\mu, \nu) \rangle$ and ABox assertions $\langle C(a) \succeq (\mu, \nu) \rangle$, $\langle R(a, b) \succeq (\mu, \nu) \rangle$ (and $\preceq$) with degrees in $L^*$.
- **Semantics:** An IF-interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ maps atomic concepts and roles into $L^*$, and evaluates complex concepts using an IF logic tuple $(T^*, S^*, N^*, I^*)$ together with the complete lattice join $\bigsqcup^{L^*}$ (for $\exists$) and meet $\bigsqcap^{L^*}$ (for $\forall$).
- **Metatheory:** Concept evaluation is closed in $L^*$ (Proposition 4.1), satisfies De Morgan and quantifier duality laws under standard De Morgan IF tuples such as Zadeh and Łukasiewicz logic (Theorem 4.1), and strictly generalizes both $f$-$\mathcal{ALC}$ and crisp $\mathcal{ALC}$ when hesitation $\pi = 0$ (Proposition 4.2).

---

## Exercises

1. **Concept Evaluation under Multiple Logics:** Using $\mathcal{I}_{\text{clin}}$ from Worked Example 4.2, compute $(\exists \text{hasLabFinding}.\text{GroundGlassOpacity})^{\mathcal{I}_{\text{clin}}}(p_2)$ and $(\forall \text{hasLabFinding}.\text{GroundGlassOpacity})^{\mathcal{I}_{\text{clin}}}(p_2)$ under both Zadeh IF logic $(T^*_Z, I^*_{KD})$ and Łukasiewicz IF logic $(T^*_{\L}, I^*_{\L})$. Compare the resulting hesitation degrees $\pi$.

2. **Duality Verification:** Using $\mathcal{I}_{\text{clin}}$ and Zadeh IF logic $(T^*_Z, S^*_Z, N^*_s, I^*_{KD})$, explicitly compute $(\neg \exists \text{hasSymptom}.\text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1)$ and $(\forall \text{hasSymptom}.\neg \text{HighFever})^{\mathcal{I}_{\text{clin}}}(p_1)$ to verify Theorem 4.1(4) numerically.

3. **IF-GCI Satisfaction:** Check whether $\mathcal{I}_{\text{clin}}$ satisfies $\langle \text{ViralPneumonia} \sqcap \text{BacterialPneumonia} \sqsubseteq \bot,\; (0.70, 0.20) \rangle$ under:
   (a) Zadeh IF logic $(T^*_Z, I^*_{KD})$, and
   (b) Łukasiewicz IF logic $(T^*_{\L}, I^*_{\L})$.

4. **Hesitation Monotonicity:** Suppose $\pi_A^{\mathcal{I}}(x) = 0.30$ and $\pi_B^{\mathcal{I}}(x) = 0.40$. What are the minimum and maximum possible values of $\pi_{(A \sqcap B)}^{\mathcal{I}}(x)$ under $T^*_Z$? Construct concrete pairs $A^{\mathcal{I}}(x), B^{\mathcal{I}}(x) \in L^*$ achieving each bound.

5. **Non-Equivalence of IF-Implication Choices:** Define the residuated implication of $T^*_Z$ (Gödel IF implication) and show by a counterexample in $\mathcal{IF}$-$\mathcal{ALC}$ that Theorem 4.1(4) can fail if $I^*$ is not the $S$-implication $S^*(N^*_s(a), b)$.

6. **Clinical Ontology Modeling:** Extend $\mathcal{K}_{\text{triage}}$ with a concept `SevereHypoxia` and a role `hasOximetry`. Write two IF-TBox axioms and two IF-ABox assertions capturing a patient with borderline pulse oximetry ($\mu = 0.50, \nu = 0.20, \pi = 0.30$), and verify that your extended interpretation satisfies the new axioms under Łukasiewicz IF logic.

---

[← Previous: Chapter 3](./chapter-03-fuzzy-description-logics.md) | [Table of Contents](./README.md) | [Next: Chapter 5 →](./chapter-05-expressive-ifdl-extensions.md)
