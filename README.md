# Foundations of Intuitionistic Fuzzy Description Logic

**A Graduate & Advanced Undergraduate Textbook on Knowledge Representation Under Vagueness, Counter-Evidence, and Hesitation**

<p align="center">
  <img src="assets/foundations-ifdl-cover.png" alt="Foundations of Intuitionistic Fuzzy Description Logic book cover" width="720">
</p>

---
## software

use marktext to view https://github.com/marktext/marktext/tree/v0.24.0

## Preface

Modern intelligent systems rarely operate in a world of crisp, binary truths. Whether a clinical decision-support system is diagnosing a patient with incomplete lab results, an autonomous vehicle is fusing noisy LiDAR and camera detections in heavy fog, or a risk engine is evaluating a loan applicant with conflicting credit signals, knowledge representation systems must reason rigorously with **partial truth**, **explicit counter-evidence**, and **epistemic hesitation**.

Classical **Description Logics (DLs)** provide the formal backbone of the Semantic Web and the Web Ontology Language (OWL), offering decidable fragments of first-order logic with clean, well-understood reasoning algorithms. **Fuzzy Description Logics (FDLs)** extend classical DLs by replacing binary truth values $\{0, 1\}$ with degrees of truth in $[0, 1]$. However, standard fuzzy logics conflate *lack of evidence* with *evidence against*: a membership degree of $0.5$ cannot distinguish between "we have strong evidence both for and against" and "we have no evidence at all."

**Intuitionistic Fuzzy Description Logic (IFDL)** resolves this limitation by combining Description Logics with **Atanassov's Intuitionistic Fuzzy Sets (IFSs)**. Every assertion and concept membership is characterized by two independent—yet coupled—quantities:
- a **membership degree** $\mu \in [0, 1]$ (positive evidence), and
- a **non-membership degree** $\nu \in [0, 1]$ (negative evidence),

subject to $\mu + \nu \le 1$, which naturally induces a **hesitation margin** (indeterminacy) $\pi = 1 - \mu - \nu$.

### Pedagogical Philosophy

This textbook is designed around four core principles:

1. **Strict Concept-Before-Use Ordering:** Every mathematical symbol, logical operator, semantic construct, and algorithmic rule is formally defined *before* it is used in any subsequent definition, theorem, example, or exercise.
2. **Real-World Grounding:** Every new formal concept is immediately illustrated with a concrete, real-world scenario (clinical diagnosis, autonomous perception, smart-city monitoring, financial risk, and recommender systems).
3. **Visual Intuition via Diagrams:** Mermaid diagrams accompany every major conceptual shift, illustrating concept lattices, semantic interpretations, tableau expansion trees, and system architectures.
4. **Formal Rigor with Worked Examples:** Definitions, propositions, and theorems are paired with step-by-step worked calculations and end-of-chapter exercises.

---

## Concept Dependency Graph

The following dependency graph guarantees that every concept is defined before it is referenced in later chapters:

```mermaid
flowchart TD
    C1["Ch 1: Crisp Sets, Fuzzy Sets, & Intuitionistic Fuzzy Sets<br/>(μ, ν, π, L*, t-norms, t-conorms, implications)"]
    C2["Ch 2: Classical Description Logics<br/>(ALC Syntax, Crisp Interpretations, TBox, ABox, Reasoning)"]
    C3["Ch 3: Fuzzy Description Logics<br/>(f-ALC, [0,1]-Interpretations, Graded Axioms)"]
    C4["Ch 4: Intuitionistic Fuzzy DL (IF-ALC)<br/>(L*-Interpretations, IF-TBox, IF-ABox, Semantics)"]
    C5["Ch 5: Expressive IFDL Extensions<br/>(IF-SHI, IF-SHIN, IF-SROIQ, Modifiers, Datatypes)"]
    C6["Ch 6: Reasoning & Tableau Algorithms<br/>(BIFB, Clash Conditions, Blocking, MILP Reduction)"]
    C7["Ch 7: Complexity & Optimization<br/>(PSpace/ExpTime, IF-EL++, IF-DL-Lite)"]
    C8["Ch 8: Forward Chaining Reasoning<br/>(IF-RL, IF-Datalog, T_P Fixpoint, Semi-Naive)"]
    C9["Ch 9: Real-World Case Studies<br/>(Medical Triage, Autonomous Vehicles, Trust RecSys)"]
    AA["Appendix A: Master Notation & Exercise Solutions"]

    C1 --> C3
    C2 --> C3
    C1 --> C4
    C2 --> C4
    C3 --> C4
    C4 --> C5
    C4 --> C6
    C5 --> C6
    C6 --> C7
    C7 --> C8
    C5 --> C9
    C6 --> C9
    C7 --> C9
    C8 --> C9
    C9 --> AA
```

---

## Table of Contents

### Part I: Foundations
1. [Chapter 1: From Crisp Sets to Intuitionistic Fuzzy Sets](./chapter-01-from-crisp-to-intuitionistic-fuzzy-sets.md)
   - 1.1 Classical (Crisp) Sets and Characteristic Functions
   - 1.2 Fuzzy Sets and $\alpha$-Cuts
   - 1.3 Atanassov's Intuitionistic Fuzzy Sets (IFSs)
   - 1.4 The Intuitionistic Fuzzy Value Lattice $L^*$
   - 1.5 Intuitionistic Fuzzy Logical Connectives ($t$-norms, $t$-conorms, negations, implications)
   - 1.6 Summary & Exercises
2. [Chapter 2: Classical Description Logics](./chapter-02-classical-description-logics.md)
   - 2.1 Motivation: Structured Knowledge Representation
   - 2.2 Syntax of $\mathcal{ALC}$
   - 2.3 Semantics of $\mathcal{ALC}$
   - 2.4 Knowledge Bases: TBox and ABox
   - 2.5 Classical Reasoning Tasks
   - 2.6 Beyond $\mathcal{ALC}$: $\mathcal{SHOIN}$ and $\mathcal{SROIQ}$
   - 2.7 Summary & Exercises
3. [Chapter 3: Fuzzy Description Logics](./chapter-03-fuzzy-description-logics.md)
   - 3.1 Why Crisp Logic Fails for Graded Concepts
   - 3.2 Fuzzy Interpretations and $f$-$\mathcal{ALC}$
   - 3.3 Fuzzy TBoxes and Fuzzy ABoxes
   - 3.4 Families of Fuzzy Semantics (Zadeh, Łukasiewicz, Gödel, Product)
   - 3.5 The Epistemic Gap: Why $[0,1]$ Is Not Enough
   - 3.6 Summary & Exercises

### Part II: Intuitionistic Fuzzy Description Logic (IFDL)
4. [Chapter 4: Syntax and Semantics of $\mathcal{IF}$-$\mathcal{ALC}$](./chapter-04-syntax-and-semantics-of-if-alc.md)
   - 4.1 Syntax of $\mathcal{IF}$-$\mathcal{ALC}$ Concepts, Roles, and Axioms
   - 4.2 Intuitionistic Fuzzy Interpretations over $L^*$
   - 4.3 Semantic Evaluation of Complex Concepts
   - 4.4 Satisfaction of IF-TBox and IF-ABox Axioms
   - 4.5 Properties and Equivalences in $\mathcal{IF}$-$\mathcal{ALC}$
   - 4.6 Summary & Exercises
5. [Chapter 5: Expressive IFDL Extensions](./chapter-05-expressive-ifdl-extensions.md)
   - 5.1 Role Hierarchies, Transitivity, and Inverse Roles ($\mathcal{IF}$-$\mathcal{SHI}$)
   - 5.2 Qualified Number Restrictions ($\mathcal{IF}$-$\mathcal{SHIN}$ / $\mathcal{IF}$-$\mathcal{SHIQ}$)
   - 5.3 Nominals and $\mathcal{IF}$-$\mathcal{SROIQ}$
   - 5.4 Intuitionistic Fuzzy Concrete Domains and Datatypes
   - 5.5 Linguistic Modifiers (Hedges) in IFDL
   - 5.6 Summary & Exercises

### Part III: Reasoning and Algorithms
6. [Chapter 6: Reasoning Tasks and Tableau Algorithms](./chapter-06-reasoning-tasks-and-tableau-algorithms.md)
   - 6.1 Formal Reasoning Tasks in IFDL
   - 6.2 Best Intuitionistic Fuzzy Degree Bounds (BIFB)
   - 6.3 Reductions to IF-KB Satisfiability
   - 6.4 A Tableau Calculus for $\mathcal{IF}$-$\mathcal{ALC}$
   - 6.5 Blocking, Termination, Soundness, and Completeness
   - 6.6 Reduction to Mixed-Integer Linear Programming (MILP)
   - 6.7 Summary & Exercises
7. [Chapter 7: Computational Complexity and Optimization](./chapter-07-complexity-and-optimization.md)
   - 7.1 Complexity Landscape of IFDL
   - 7.2 Optimization Techniques for Tableau and MILP Reasoners
   - 7.3 Tractable Fragments: $\mathcal{IF}$-$\mathcal{EL}^{++}$ and $\mathcal{IF}$-DL-Lite
   - 7.4 Summary & Exercises
8. [Chapter 8: Forward Chaining and Materialization-Based Reasoning](./chapter-08-forward-chaining-reasoning.md)
   - 8.1 Motivation: Backward Chaining vs. Forward Chaining
   - 8.2 $\mathcal{IF}$-Horn-$\mathcal{ALC}$ and $\mathcal{IF}$-RL
   - 8.3 $\mathcal{IF}$-Datalog and Immediate Consequence Operator $T_{\mathcal{P}}$
   - 8.4 Fixpoint Semantics and Knaster–Tarski Theorem over $L^*$
   - 8.5 Semi-Naive Evaluation and Delta Tracking
   - 8.6 Stratification and Incremental Materialization
   - 8.7 Summary & Exercises

### Part IV: Applications and Practice
9. [Chapter 9: Real-World Applications and Case Studies](./chapter-09-real-world-applications-and-case-studies.md)
   - 9.1 Case Study 1: Clinical Triage and Differential Diagnosis
   - 9.2 Case Study 2: Autonomous Vehicle Sensor Fusion and Scene Safety
   - 9.3 Case Study 3: Trust-Aware E-Commerce Recommender Systems
   - 9.4 Engineering Blueprint: Encoding and Reasoning with IFDL Ontologies
   - 9.5 Summary & Exercises
- [Appendix A: Master Notation Reference and Selected Exercise Solutions](./appendix-a-notation-and-solutions.md)

---

## Master Notation Table

All chapters adhere strictly to the following notation (each symbol is formally defined upon first appearance):

| Symbol | Meaning | First Defined |
| :--- | :--- | :--- |
| $X$ | Non-empty universe of discourse (domain) | Chapter 1, Def. 1.1 |
| $\chi_A(x)$ | Crisp characteristic function of set $A$ | Chapter 1, Def. 1.2 |
| $\mu_A(x)$ | Membership degree of $x$ in (intuitionistic) fuzzy set $A$ | Chapter 1, Def. 1.3 & 1.5 |
| $\nu_A(x)$ | Non-membership degree of $x$ in IFS $A$ | Chapter 1, Def. 1.5 |
| $\pi_A(x)$ | Hesitation margin: $1 - \mu_A(x) - \nu_A(x)$ | Chapter 1, Def. 1.6 |
| $L^*$ | Intuitionistic fuzzy value lattice $\{(\mu,\nu) \in [0,1]^2 \mid \mu+\nu \le 1\}$ | Chapter 1, Def. 1.7 |
| $\le_{L^*}$ | Lattice partial order on $L^*$ | Chapter 1, Def. 1.7 |
| $T^*, S^*, N^*, I^*$ | IF $t$-norm, $t$-conorm, negation, and implication | Chapter 1, Def. 1.9–1.12 |
| $N_C, N_R, N_I$ | Sets of concept names, role names, individual names | Chapter 2, Def. 2.1 |
| $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ | Interpretation (crisp, fuzzy, or IF depending on chapter) | Chapter 2, 3, 4 |
| $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ | Knowledge Base (TBox $\mathcal{T}$, ABox $\mathcal{A}$) | Chapter 2, Def. 2.5 |
| $\mathcal{IF}$-$\mathcal{ALC}$ | Intuitionistic Fuzzy $\mathcal{ALC}$ Description Logic | Chapter 4, Def. 4.1 |
| $\langle C \sqsubseteq D, (\mu, \nu) \rangle$ | IF-GCI axiom with lower-bound IF degree $(\mu, \nu)$ | Chapter 4, Def. 4.2 |
| $\langle C(a) \succeq (\mu, \nu) \rangle$ | IF-ABox concept assertion (lower bound) | Chapter 4, Def. 4.2 |
| $\text{glb}, \text{lub}$ | Greatest lower bound / Least upper bound in $L^*$ | Chapter 6, Def. 6.2 |
