# Chapter 2: Classical Description Logics

## Learning Objectives

By the end of this chapter, you should be able to:
1. **Formalize** a Description Logic vocabulary (signature) $\Sigma = (N_C, N_R, N_I)$ and construct complex concepts in the canonical logic $\mathcal{ALC}$.
2. **Define** crisp interpretations $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ and compute the semantic denotation $C^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}}$ of arbitrary $\mathcal{ALC}$ concept expressions using classical set theory.
3. **Distinguish** between terminological knowledge (TBox axioms) and assertional knowledge (ABox assertions) in a Knowledge Base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, and verify when $\mathcal{I}$ is a model of $\mathcal{K}$.
4. **Formulate** and **solve** the five core classical reasoning tasks—Knowledge Base satisfiability, concept satisfiability, subsumption, equivalence, and instance checking—and prove how subsumption and instance checking reduce to Knowledge Base unsatisfiability.
5. **Explain** the Open-World Assumption (OWA) and contrast it with the Closed-World Assumption (CWA) of relational databases.
6. **Identify** the expressive extensions beyond $\mathcal{ALC}$—role hierarchies ($\mathcal{H}$), transitive roles ($\mathcal{S}$), inverse roles ($\mathcal{I}$), nominals ($\mathcal{O}$), and qualified number restrictions ($\mathcal{Q}$)—that yield the expressive logics $\mathcal{SHOIQ}$, $\mathcal{SHOIN}$, and $\mathcal{SROIQ}$ underlying the Web Ontology Language (OWL).

---

## 2.1 Motivation: Structured Knowledge Representation

In Chapter 1, we established the foundations of crisp set theory: given a non-empty universe of discourse $X$, every subset $A \subseteq X$ is completely determined by a binary characteristic function $\chi_A : X \to \{0, 1\}$. While crisp sets provide a mathematically clean foundation for grouping objects, intelligent systems require more than an unstructured collection of unrelated sets. They need a **formal language** to describe *how* categories relate to one another, *how* objects are connected through binary relationships, and *how* new facts can be logically inferred from existing knowledge.

Consider a **Hospital Clinical Decision-Support System**. The system must represent domain knowledge such as:
- Every viral infection is a disease.
- A patient who exhibits a high fever and a cough might be flagged for respiratory screening.
- If `alice` is a patient and `alice` has symptom `fever_101`, and every individual with a symptom in the `Fever` category is `Symptomatic`, then the system must automatically deduce that `alice` is `Symptomatic`—even if that fact was never explicitly entered.

First-Order Logic (FOL) is expressive enough to encode all of these statements, yet unrestricted FOL is **undecidable**: no algorithm can exist that always terminates and correctly answers whether an arbitrary FOL formula is satisfiable. **Description Logics (DLs)** are a family of knowledge representation formalisms specifically designed to occupy the sweet spot between expressivity and computational tractability. Most DLs correspond to decidable fragments of first-order logic (typically the two-variable fragment $\text{FO}^2$ or the guarded fragment), equipped with variable-free syntax centered on three primitive building blocks:
1. **Concepts** (unary predicates), representing sets of individuals (e.g., `Patient`, `Disease`, `Fever`).
2. **Roles** (binary predicates), representing binary relationships between individuals (e.g., `hasSymptom`, `treatedBy`).
3. **Individuals** (constants), representing specific named entities in the domain (e.g., `alice`, `bob`, `fever_101`).

```mermaid
flowchart TB
    subgraph KB["Description Logic Knowledge Base K = (T, A)"]
        direction LR
        subgraph TBox["TBox (T): Terminological Knowledge (Schema)"]
            T1["General Concept Inclusions: C ⊑ D"]
            T2["Concept Equivalences: C ≡ D"]
            T3["Example: ViralInfection ⊑ Disease"]
        end
        subgraph ABox["ABox (A): Assertional Knowledge (Data)"]
            A1["Concept Assertions: C(a)"]
            A2["Role Assertions: R(a, b)"]
            A3["Example: Patient(alice), hasSymptom(alice, fever_101)"]
        end
    end

    Sig["Signature Σ = (N_C, N_R, N_I)<br/>Atomic Concepts, Roles, Individuals"] --> KB
    KB --> Reasoner["DL Reasoner<br/>(Satisfiability, Subsumption, Instance Checking)"]
```

In this chapter, we study **classical** (crisp) Description Logics, focusing on the foundational logic $\mathcal{ALC}$ (*Attributive Language with Complements*). Everything in this chapter is strictly binary: an individual either belongs to a concept or does not, and a pair of individuals either stands in a role relationship or does not. Mastering this crisp machinery is essential before we generalize truth values to $[0, 1]$ in Chapter 3 and to the intuitionistic fuzzy lattice $L^*$ in Chapter 4.

---

## 2.2 Syntax of $\mathcal{ALC}$

Every Description Logic begins by fixing the vocabulary of symbols from which concepts, roles, and assertions are built.

**Definition 2.1 (Vocabulary / Signature).**
A *Description Logic signature* (or *vocabulary*) is a triple
$$
\Sigma = (N_C, N_R, N_I)
$$
consisting of three pairwise disjoint, countably infinite (or finite) sets:
- $N_C$: the set of **atomic concept names** (e.g., `Patient`, `Disease`, `Symptom`),
- $N_R$: the set of **atomic role names** (e.g., `hasSymptom`, `treatedBy`),
- $N_I$: the set of **individual names** (e.g., `alice`, `bob`, `fever_101`).

We assume that $N_C$, $N_R$, and $N_I$ are mutually disjoint so that no symbol is simultaneously used as a concept, a role, and an individual.

**Example 2.1 (Hospital Clinical Ontology Signature).**
Throughout this chapter, we will build and reason over a running **Hospital Clinical Ontology** with signature $\Sigma_{\text{hosp}} = (N_C, N_R, N_I)$ where:
- $N_C = \{\text{Patient}, \text{Physician}, \text{Disease}, \text{ViralInfection}, \text{BacterialInfection}, \text{Symptom}, \text{Fever}, \text{Cough}, \text{CriticalCase}\}$,
- $N_R = \{\text{hasSymptom}, \text{diagnosedWith}, \text{treatedBy}\}$,
- $N_I = \{\text{alice}, \text{bob}, \text{dr\_smith}, \text{fever\_101}, \text{flu\_a}\}$.

From the atomic symbols in $\Sigma$, we inductively construct complex concept expressions using Boolean connectives and role quantifiers.

**Definition 2.2 (Syntax of $\mathcal{ALC}$ Concepts).**
Let $\Sigma = (N_C, N_R, N_I)$ be a signature. The set of **$\mathcal{ALC}$ concept descriptions** (or simply *concepts*) is defined inductively by the following grammar:
$$
C, D ::= A \mid \top \mid \bot \mid \neg C \mid C \sqcap D \mid C \sqcup D \mid \exists R.C \mid \forall R.C
$$
where $A \in N_C$ is an atomic concept name and $R \in N_R$ is an atomic role name.

Each constructor has a standard reading:
- $A$: an **atomic concept**.
- $\top$ (*top*): the **universal concept**, representing the entire domain.
- $\bot$ (*bottom*): the **empty (unsatisfiable) concept**.
- $\neg C$: **concept negation** (complement), representing individuals not in $C$.
- $C \sqcap D$: **concept conjunction** (intersection), representing individuals in both $C$ and $D$.
- $C \sqcup D$: **concept disjunction** (union), representing individuals in $C$, or $D$, or both.
- $\exists R.C$: **existential restriction**, representing individuals that have *at least one* $R$-successor belonging to $C$.
- $\forall R.C$: **value restriction** (universal restriction), representing individuals *all* of whose $R$-successors belong to $C$.

By convention, unary operators ($\neg$, $\exists R.$, $\forall R.$) bind more tightly than binary operators ($\sqcap$, $\sqcup$), and $\sqcap$ binds more tightly than $\sqcup$. Parentheses are used whenever needed for clarity.

**Example 2.2 (Hospital Concepts in $\mathcal{ALC}$).**
Using the signature $\Sigma_{\text{hosp}}$ from Example 2.1, we can express complex clinical descriptions purely in $\mathcal{ALC}$:
1. **Febrile patient:** A patient who has at least one symptom that is a fever:
   $$
\text{Patient} \sqcap \exists \text{hasSymptom}.\text{Fever}
$$
2. **Non-viral disease:** A disease that is not a viral infection:
   $$
\text{Disease} \sqcap \neg \text{ViralInfection}
$$
3. **Patient with either fever or cough:**
   $$
\text{Patient} \sqcap (\exists \text{hasSymptom}.\text{Fever} \sqcup \exists \text{hasSymptom}.\text{Cough})
$$
4. **Patient all of whose treatments are by physicians** (i.e., if they are treated by anyone, that entity is a physician):
   $$
\text{Patient} \sqcap \forall \text{treatedBy}.\text{Physician}
$$
5. **Asymptomatic patient:** A patient who has no symptoms at all. Notice how this is expressed using $\bot$ or $\neg$:
   $$
\text{Patient} \sqcap \forall \text{hasSymptom}.\bot \quad \text{or equivalently} \quad \text{Patient} \sqcap \neg(\exists \text{hasSymptom}.\top)
$$

---

## 2.3 Semantics of $\mathcal{ALC}$

Syntax alone only specifies which strings of symbols are well-formed; it does not assign meaning to them. In classical Description Logics, meaning is given via **model-theoretic (Tarskian) semantics** grounded in crisp set theory.

**Definition 2.3 (Crisp Interpretation and Semantics of $\mathcal{ALC}$).**
Let $\Sigma = (N_C, N_R, N_I)$ be a signature. A **crisp interpretation** is a pair $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ where:
- $\Delta^{\mathcal{I}}$ is a non-empty set called the **domain** (or *universe of discourse*), and
- $\cdot^{\mathcal{I}}$ is an **interpretation function** that maps:
  1. each atomic concept $A \in N_C$ to a subset $A^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}}$,
  2. each atomic role $R \in N_R$ to a binary relation $R^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$,
  3. each individual name $a \in N_I$ to a domain element $a^{\mathcal{I}} \in \Delta^{\mathcal{I}}$.

The interpretation function $\cdot^{\mathcal{I}}$ is extended inductively to all $\mathcal{ALC}$ concept descriptions as follows:
$$
\begin{aligned}
\top^{\mathcal{I}} &= \Delta^{\mathcal{I}} \\
\bot^{\mathcal{I}} &= \emptyset \\
(\neg C)^{\mathcal{I}} &= \Delta^{\mathcal{I}} \setminus C^{\mathcal{I}} \\
(C \sqcap D)^{\mathcal{I}} &= C^{\mathcal{I}} \cap D^{\mathcal{I}} \\
(C \sqcup D)^{\mathcal{I}} &= C^{\mathcal{I}} \cup D^{\mathcal{I}} \\
(\exists R.C)^{\mathcal{I}} &= \{ x \in \Delta^{\mathcal{I}} \mid \exists y \in \Delta^{\mathcal{I}} \text{ such that } (x, y) \in R^{\mathcal{I}} \text{ and } y \in C^{\mathcal{I}} \} \\
(\forall R.C)^{\mathcal{I}} &= \{ x \in \Delta^{\mathcal{I}} \mid \forall y \in \Delta^{\mathcal{I}}, \text{ if } (x, y) \in R^{\mathcal{I}} \text{ then } y \in C^{\mathcal{I}} \}
\end{aligned}
$$

Notice a subtle but crucial property of the value restriction $(\forall R.C)^{\mathcal{I}}$: the condition *"if $(x, y) \in R^{\mathcal{I}}$ then $y \in C^{\mathcal{I}}$"* is **vacuously true** whenever $x$ has *no* $R$-successors at all! Thus, an individual $x$ with zero `hasSymptom` edges belongs to $(\forall \text{hasSymptom}.\bot)^{\mathcal{I}}$ because there is no $y$ with $(x, y) \in \text{hasSymptom}^{\mathcal{I}}$ that could violate $y \in \emptyset$. This explains why $\forall R.\bot$ and $\neg \exists R.\top$ denote the exact same set of individuals.

**Example 2.3 (A Crisp Interpretation of the Hospital Ontology).**
Consider an interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ with domain:
$$
\Delta^{\mathcal{I}} = \{ p_1, p_2, d_1, s_1, s_2, v_1 \}
$$
Let the individual names map to domain elements as:
$$
\text{alice}^{\mathcal{I}} = p_1, \quad \text{bob}^{\mathcal{I}} = p_2, \quad \text{dr\_smith}^{\mathcal{I}} = d_1, \quad \text{fever\_101}^{\mathcal{I}} = s_1, \quad \text{flu\_a}^{\mathcal{I}} = v_1.
$$
Let the atomic concepts and roles be interpreted as:
- $\text{Patient}^{\mathcal{I}} = \{p_1, p_2\}$
- $\text{Physician}^{\mathcal{I}} = \{d_1\}$
- $\text{Disease}^{\mathcal{I}} = \{v_1\}$
- $\text{ViralInfection}^{\mathcal{I}} = \{v_1\}$
- $\text{Symptom}^{\mathcal{I}} = \{s_1, s_2\}$
- $\text{Fever}^{\mathcal{I}} = \{s_1\}$
- $\text{Cough}^{\mathcal{I}} = \{s_2\}$
- $\text{hasSymptom}^{\mathcal{I}} = \{(p_1, s_1), (p_1, s_2)\}$
- $\text{diagnosedWith}^{\mathcal{I}} = \{(p_1, v_1)\}$
- $\text{treatedBy}^{\mathcal{I}} = \{(p_1, d_1), (p_2, d_1)\}$

```mermaid
graph LR
    p1(("p1 (alice)<br/>Patient")) -->|hasSymptom| s1(("s1 (fever_101)<br/>Symptom, Fever"))
    p1 -->|hasSymptom| s2(("s2<br/>Symptom, Cough"))
    p1 -->|diagnosedWith| v1(("v1 (flu_a)<br/>Disease, ViralInfection"))
    p1 -->|treatedBy| d1(("d1 (dr_smith)<br/>Physician"))
    p2(("p2 (bob)<br/>Patient")) -->|treatedBy| d1
```

Let us evaluate the complex concepts from Example 2.2 under $\mathcal{I}$:
1. $(\text{Patient} \sqcap \exists \text{hasSymptom}.\text{Fever})^{\mathcal{I}}$:
   - $p_1 \in \text{Patient}^{\mathcal{I}}$, $(p_1, s_1) \in \text{hasSymptom}^{\mathcal{I}}$, and $s_1 \in \text{Fever}^{\mathcal{I}}$. Hence $p_1$ is in the extension.
   - $p_2 \in \text{Patient}^{\mathcal{I}}$, but $p_2$ has no `hasSymptom` pairs in $\text{hasSymptom}^{\mathcal{I}}$. Hence $p_2$ is not in the extension.
   - Result: $\{p_1\}$.
2. $(\text{Patient} \sqcap \forall \text{treatedBy}.\text{Physician})^{\mathcal{I}}$:
   - Both $p_1$ and $p_2$ only have `treatedBy` edges pointing to $d_1 \in \text{Physician}^{\mathcal{I}}$.
   - Result: $\{p_1, p_2\}$.
3. $(\text{Patient} \sqcap \forall \text{hasSymptom}.\bot)^{\mathcal{I}}$:
   - $p_1$ has `hasSymptom` edges to $s_1, s_2 \notin \emptyset$, so $p_1$ is excluded.
   - $p_2$ has *no* `hasSymptom` edges, so the universal condition holds vacuously!
   - Result: $\{p_2\}$.

**Proposition 2.1 (Dualities and Equivalences in $\mathcal{ALC}$).**
For any $\mathcal{ALC}$ concepts $C, D$, any role $R \in N_R$, and any crisp interpretation $\mathcal{I}$:
1. $(\neg \neg C)^{\mathcal{I}} = C^{\mathcal{I}}$ (Double Negation)
2. $(\neg (C \sqcap D))^{\mathcal{I}} = (\neg C \sqcup \neg D)^{\mathcal{I}}$ and $(\neg (C \sqcup D))^{\mathcal{I}} = (\neg C \sqcap \neg D)^{\mathcal{I}}$ (De Morgan's Laws)
3. $(\neg \exists R.C)^{\mathcal{I}} = (\forall R.\neg C)^{\mathcal{I}}$ and $(\neg \forall R.C)^{\mathcal{I}} = (\exists R.\neg C)^{\mathcal{I}}$ (Quantifier Duality)

*Proof.*
Parts (1) and (2) follow immediately from the standard laws of crisp set complementation, intersection, and union on $\Delta^{\mathcal{I}}$. For part (3), let $x \in \Delta^{\mathcal{I}}$. Then:
$$
\begin{aligned}
x \in (\neg \exists R.C)^{\mathcal{I}}
&\iff x \notin (\exists R.C)^{\mathcal{I}} \\
&\iff \neg \big(\exists y \in \Delta^{\mathcal{I}} : (x, y) \in R^{\mathcal{I}} \land y \in C^{\mathcal{I}}\big) \\
&\iff \forall y \in \Delta^{\mathcal{I}} : (x, y) \in R^{\mathcal{I}} \implies y \notin C^{\mathcal{I}} \\
&\iff \forall y \in \Delta^{\mathcal{I}} : (x, y) \in R^{\mathcal{I}} \implies y \in (\neg C)^{\mathcal{I}} \\
&\iff x \in (\forall R.\neg C)^{\mathcal{I}}.
\end{aligned}
$$
The second identity follows by substituting $\neg C$ for $C$ and applying double negation. $\blacksquare$

---

## 2.4 Knowledge Bases: TBox and ABox

A Description Logic **Knowledge Base** (KB) separates general domain rules (the *schema*) from facts about specific individuals (the *data*). This separation mirrors the distinction between a database schema and database instances, or between classes and objects in object-oriented modeling.

### 2.4.1 The TBox (Terminological Box)

The **TBox** captures intensional, vocabulary-level knowledge: how concepts are related to one another, independent of any particular individuals.

**Definition 2.4 (TBox Axioms).**
Let $C, D$ be $\mathcal{ALC}$ concept descriptions.
- A **General Concept Inclusion (GCI)** is an expression of the form
  $$
C \sqsubseteq D
$$
  read as "$C$ is subsumed by $D$" (or "every $C$ is a $D$").
- A **Concept Equivalence** axiom is an expression of the form
  $$
C \equiv D
$$
  which is syntactic shorthand for the pair of GCIs $C \sqsubseteq D$ and $D \sqsubseteq C$.

A **TBox** $\mathcal{T}$ is a finite set of GCIs and concept equivalence axioms.

An interpretation $\mathcal{I}$ **satisfies** a GCI $C \sqsubseteq D$ (written $\mathcal{I} \models C \sqsubseteq D$) if and only if
$$
C^{\mathcal{I}} \subseteq D^{\mathcal{I}}.
$$
It **satisfies** $C \equiv D$ (written $\mathcal{I} \models C \equiv D$) if and only if $C^{\mathcal{I}} = D^{\mathcal{I}}$. An interpretation $\mathcal{I}$ is a **model** of a TBox $\mathcal{T}$ ($\mathcal{I} \models \mathcal{T}$) if it satisfies every axiom in $\mathcal{T}$.

**Example 2.4 (Hospital TBox $\mathcal{T}_{\text{hosp}}$).**
We encode the clinical rules of our hospital domain in a TBox $\mathcal{T}_{\text{hosp}}$:
1. Every viral infection is a disease:
   $$
\text{ViralInfection} \sqsubseteq \text{Disease}
$$
2. Every bacterial infection is a disease, and no disease is both viral and bacterial:
   $$
\text{BacterialInfection} \sqsubseteq \text{Disease}, \qquad \text{ViralInfection} \sqcap \text{BacterialInfection} \sqsubseteq \bot
$$
3. Both fever and cough are symptoms:
   $$
\text{Fever} \sqsubseteq \text{Symptom}, \qquad \text{Cough} \sqsubseteq \text{Symptom}
$$
4. A **CriticalCase** is defined as a patient who has a fever and is diagnosed with some disease:
   $$
\text{CriticalCase} \equiv \text{Patient} \sqcap \exists \text{hasSymptom}.\text{Fever} \sqcap \exists \text{diagnosedWith}.\text{Disease}
$$
5. Every patient is treated exclusively by physicians:
   $$
\text{Patient} \sqsubseteq \forall \text{treatedBy}.\text{Physician}
$$

### 2.4.2 The ABox (Assertional Box)

The **ABox** captures extensional, ground-level knowledge about specific named individuals in $N_I$.

**Definition 2.5 (ABox Assertions and Knowledge Base).**
Let $\Sigma = (N_C, N_R, N_I)$ be a signature, $C$ be an $\mathcal{ALC}$ concept description, $R \in N_R$ be a role name, and $a, b \in N_I$ be individual names.
- A **concept assertion** is an expression of the form $C(a)$ (read: "$a$ is an instance of $C$").
- A **role assertion** is an expression of the form $R(a, b)$ (read: "$a$ is $R$-related to $b$").

An **ABox** $\mathcal{A}$ is a finite set of concept and role assertions. A **Knowledge Base** (KB) is a pair $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, where $\mathcal{T}$ is a TBox and $\mathcal{A}$ is an ABox.

An interpretation $\mathcal{I}$ **satisfies** a concept assertion $C(a)$ ($\mathcal{I} \models C(a)$) if and only if $a^{\mathcal{I}} \in C^{\mathcal{I}}$, and **satisfies** a role assertion $R(a, b)$ ($\mathcal{I} \models R(a, b)$) if and only if $(a^{\mathcal{I}}, b^{\mathcal{I}}) \in R^{\mathcal{I}}$.

**Definition 2.6 (Model of a Knowledge Base).**
An interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ is a **model** of a Knowledge Base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, written $\mathcal{I} \models \mathcal{K}$, if and only if:
1. $\mathcal{I} \models \alpha$ for every axiom $\alpha \in \mathcal{T}$, and
2. $\mathcal{I} \models \beta$ for every assertion $\beta \in \mathcal{A}$.

**Example 2.5 (Hospital ABox $\mathcal{A}_{\text{hosp}}$ and Model Verification).**
Let $\mathcal{A}_{\text{hosp}}$ contain the following clinical records:
$$
\begin{aligned}
&\text{Patient}(\text{alice}), \quad \text{Patient}(\text{bob}), \quad \text{Physician}(\text{dr\_smith}), \\
&\text{Fever}(\text{fever\_101}), \quad \text{ViralInfection}(\text{flu\_a}), \\
&\text{hasSymptom}(\text{alice}, \text{fever\_101}), \quad \text{diagnosedWith}(\text{alice}, \text{flu\_a}), \\
&\text{treatedBy}(\text{alice}, \text{dr\_smith}), \quad \text{treatedBy}(\text{bob}, \text{dr\_smith}).
\end{aligned}
$$
Let $\mathcal{K}_{\text{hosp}} = (\mathcal{T}_{\text{hosp}}, \mathcal{A}_{\text{hosp}})$. Notice that the interpretation $\mathcal{I}$ from Example 2.3 satisfies every GCI in $\mathcal{T}_{\text{hosp}}$ (provided we set $\text{BacterialInfection}^{\mathcal{I}} = \emptyset$ and $\text{CriticalCase}^{\mathcal{I}} = \{p_1\}$) and every assertion in $\mathcal{A}_{\text{hosp}}$. Therefore, $\mathcal{I} \models \mathcal{K}_{\text{hosp}}$, so $\mathcal{I}$ is a model of $\mathcal{K}_{\text{hosp}}$.

### 2.4.3 The Open-World Assumption (OWA)

A fundamental semantic feature of Description Logics is the **Open-World Assumption (OWA)**: *the absence of an assertion in $\mathcal{A}$ does not imply that the assertion is false; it merely means the truth value is unknown.*

In Example 2.5, $\mathcal{A}_{\text{hosp}}$ contains no `hasSymptom` assertion for `bob`. Under the **Closed-World Assumption (CWA)** used in standard SQL databases, querying whether `bob` is asymptomatic (`∀hasSymptom.⊥(bob)`) would return `TRUE`, because no symptom rows exist for `bob`. Under the **OWA** of Description Logics, `∀hasSymptom.⊥(bob)` is **not** entailed by $\mathcal{K}_{\text{hosp}}$: there exist models of $\mathcal{K}_{\text{hosp}}$ in which `bob` has a fever (not mentioned in $\mathcal{A}_{\text{hosp}}$), and other models (like $\mathcal{I}$ in Example 2.3) in which `bob` has no symptoms. Unless we explicitly assert `(∀hasSymptom.⊥)(bob)` in $\mathcal{A}_{\text{hosp}}$, the reasoner refuses to jump to that conclusion.

Similarly, classical DLs do not automatically enforce the **Unique Name Assumption (UNA)**: unless stated otherwise, two distinct individual names $a, b \in N_I$ *may* map to the same domain element ($a^{\mathcal{I}} = b^{\mathcal{I}}$) in some models.

---

## 2.5 Classical Reasoning Tasks

Given a Knowledge Base $\mathcal{K} = (\mathcal{T}, \mathcal{A})$, we want to automatically infer implicit knowledge that follows logically from $\mathcal{K}$ across *all* its models.

**Definition 2.7 (Classical Reasoning Tasks).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be an $\mathcal{ALC}$ Knowledge Base, $C, D$ be $\mathcal{ALC}$ concepts, and $a \in N_I$ be an individual name.
1. **KB Satisfiability:** $\mathcal{K}$ is *satisfiable* (or *consistent*) if there exists at least one interpretation $\mathcal{I}$ such that $\mathcal{I} \models \mathcal{K}$. Otherwise, $\mathcal{K}$ is *unsatisfiable* (or *inconsistent*).
2. **Concept Satisfiability:** $C$ is *satisfiable with respect to $\mathcal{K}$* if there exists a model $\mathcal{I} \models \mathcal{K}$ such that $C^{\mathcal{I}} \neq \emptyset$.
3. **Subsumption:** $D$ *subsumes* $C$ with respect to $\mathcal{K}$ (written $\mathcal{K} \models C \sqsubseteq D$) if $C^{\mathcal{I}} \subseteq D^{\mathcal{I}}$ in *every* model $\mathcal{I} \models \mathcal{K}$.
4. **Concept Equivalence:** $C$ and $D$ are *equivalent* with respect to $\mathcal{K}$ (written $\mathcal{K} \models C \equiv D$) if $C^{\mathcal{I}} = D^{\mathcal{I}}$ in *every* model $\mathcal{I} \models \mathcal{K}$ (equivalently, $\mathcal{K} \models C \sqsubseteq D$ and $\mathcal{K} \models D \sqsubseteq C$).
5. **Instance Checking:** $a$ is an *instance* of $C$ with respect to $\mathcal{K}$ (written $\mathcal{K} \models C(a)$) if $a^{\mathcal{I}} \in C^{\mathcal{I}}$ in *every* model $\mathcal{I} \models \mathcal{K}$.

**Example 2.6 (Clinical Reasoning over $\mathcal{K}_{\text{hosp}}$).**
Using $\mathcal{K}_{\text{hosp}} = (\mathcal{T}_{\text{hosp}}, \mathcal{A}_{\text{hosp}})$ from Examples 2.4 and 2.5:
- **Subsumption:** Does $\mathcal{K}_{\text{hosp}} \models \text{CriticalCase} \sqsubseteq \exists \text{hasSymptom}.\text{Symptom}$?
  *Yes.* In every model $\mathcal{I} \models \mathcal{K}_{\text{hosp}}$, if $x \in \text{CriticalCase}^{\mathcal{I}}$, then by axiom (4) of $\mathcal{T}_{\text{hosp}}$, $x \in (\exists \text{hasSymptom}.\text{Fever})^{\mathcal{I}}$, so there exists $y$ with $(x,y) \in \text{hasSymptom}^{\mathcal{I}}$ and $y \in \text{Fever}^{\mathcal{I}}$. By axiom (3), $\text{Fever}^{\mathcal{I}} \subseteq \text{Symptom}^{\mathcal{I}}$, so $y \in \text{Symptom}^{\mathcal{I}}$, hence $x \in (\exists \text{hasSymptom}.\text{Symptom})^{\mathcal{I}}$.
- **Instance Checking:** Does $\mathcal{K}_{\text{hosp}} \models \text{CriticalCase}(\text{alice})$?
  *Yes.* From $\mathcal{A}_{\text{hosp}}$, $\text{alice}^{\mathcal{I}} \in \text{Patient}^{\mathcal{I}}$, $(\text{alice}^{\mathcal{I}}, \text{fever\_101}^{\mathcal{I}}) \in \text{hasSymptom}^{\mathcal{I}}$ with $\text{fever\_101}^{\mathcal{I}} \in \text{Fever}^{\mathcal{I}}$, and $(\text{alice}^{\mathcal{I}}, \text{flu\_a}^{\mathcal{I}}) \in \text{diagnosedWith}^{\mathcal{I}}$ with $\text{flu\_a}^{\mathcal{I}} \in \text{ViralInfection}^{\mathcal{I}} \subseteq \text{Disease}^{\mathcal{I}}$ (by axiom 1). Thus $\text{alice}^{\mathcal{I}}$ satisfies the defining condition of $\text{CriticalCase}$ in every model of $\mathcal{K}_{\text{hosp}}$.
- **Concept Unsatisfiability:** Is $\text{ViralInfection} \sqcap \text{BacterialInfection}$ satisfiable w.r.t. $\mathcal{K}_{\text{hosp}}$?
  *No.* Axiom (2) forces $(\text{ViralInfection} \sqcap \text{BacterialInfection})^{\mathcal{I}} \subseteq \emptyset$ in every model $\mathcal{I}$.

A remarkable property of $\mathcal{ALC}$ (and all expressive DLs closed under negation) is that we do not need five separate reasoning algorithms. Every classical reasoning task reduces cleanly to **KB unsatisfiability** (or, in the absence of an ABox, concept unsatisfiability).

**Proposition 2.2 (Reduction of Reasoning Tasks to KB Unsatisfiability).**
Let $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ be a satisfiable $\mathcal{ALC}$ Knowledge Base, $C, D$ be $\mathcal{ALC}$ concepts, $a \in N_I$ be an individual name, and $x_{\text{fresh}} \in N_I$ be a fresh individual name not appearing in $\mathcal{K}$. Then:
1. *(Concept Satisfiability)* $C$ is satisfiable w.r.t. $\mathcal{K}$ if and only if $(\mathcal{T}, \mathcal{A} \cup \{C(x_{\text{fresh}})\})$ is satisfiable.
2. *(Subsumption)* $\mathcal{K} \models C \sqsubseteq D$ if and only if $(\mathcal{T}, \mathcal{A} \cup \{(C \sqcap \neg D)(x_{\text{fresh}})\})$ is **unsatisfiable**.
3. *(Instance Checking)* $\mathcal{K} \models C(a)$ if and only if $(\mathcal{T}, \mathcal{A} \cup \{(\neg C)(a)\})$ is **unsatisfiable**.

*Proof.*
1. ($\Rightarrow$) If $C$ is satisfiable w.r.t. $\mathcal{K}$, there is a model $\mathcal{I} \models \mathcal{K}$ and an element $d \in C^{\mathcal{I}}$. Since $x_{\text{fresh}}$ does not occur in $\mathcal{K}$, we can define an interpretation $\mathcal{I}'$ identical to $\mathcal{I}$ except $x_{\text{fresh}}^{\mathcal{I}'} = d$. Then $\mathcal{I}' \models \mathcal{K}$ and $x_{\text{fresh}}^{\mathcal{I}'} \in C^{\mathcal{I}'}$, so $\mathcal{I}' \models (\mathcal{T}, \mathcal{A} \cup \{C(x_{\text{fresh}})\})$. ($\Leftarrow$) Conversely, any model $\mathcal{I}'$ of $(\mathcal{T}, \mathcal{A} \cup \{C(x_{\text{fresh}})\})$ is also a model of $\mathcal{K}$ in which $x_{\text{fresh}}^{\mathcal{I}'} \in C^{\mathcal{I}'}$, proving $C^{\mathcal{I}'} \neq \emptyset$.
2. We have $\mathcal{K} \models C \sqsubseteq D$ iff for every model $\mathcal{I} \models \mathcal{K}$, $C^{\mathcal{I}} \subseteq D^{\mathcal{I}}$, iff for every model $\mathcal{I} \models \mathcal{K}$, $C^{\mathcal{I}} \cap (\Delta^{\mathcal{I}} \setminus D^{\mathcal{I}}) = \emptyset$, iff $(C \sqcap \neg D)$ is unsatisfiable w.r.t. $\mathcal{K}$. By part (1), this holds iff $(\mathcal{T}, \mathcal{A} \cup \{(C \sqcap \neg D)(x_{\text{fresh}})\})$ is unsatisfiable.
3. ($\Rightarrow$) Suppose $\mathcal{K} \models C(a)$. Then in every model $\mathcal{I} \models \mathcal{K}$, we have $a^{\mathcal{I}} \in C^{\mathcal{I}}$, so $a^{\mathcal{I}} \notin (\neg C)^{\mathcal{I}}$. Thus no model of $\mathcal{K}$ can satisfy $(\neg C)(a)$, meaning $(\mathcal{T}, \mathcal{A} \cup \{(\neg C)(a)\})$ is unsatisfiable. ($\Leftarrow$) Contrapositively, if $\mathcal{K} \not\models C(a)$, there exists a model $\mathcal{I} \models \mathcal{K}$ with $a^{\mathcal{I}} \notin C^{\mathcal{I}}$, hence $a^{\mathcal{I}} \in (\neg C)^{\mathcal{I}}$. Thus $\mathcal{I} \models (\mathcal{T}, \mathcal{A} \cup \{(\neg C)(a)\})$, so the augmented KB is satisfiable. $\blacksquare$

Proposition 2.2 is the algorithmic backbone of modern DL reasoners (such as Pellet, HermiT, and FaCT++): to answer any query, the reasoner negates the query, adds it to the KB, and runs a **tableau satisfiability algorithm** to search for a contradiction (clash).

---

## 2.6 Beyond $\mathcal{ALC}$: Expressive Extensions ($\mathcal{SHOIN}$ and $\mathcal{SROIQ}$)

While $\mathcal{ALC}$ is sufficient for basic Boolean and existential/universal modeling, real-world ontologies—such as medical terminologies (SNOMED CT, NCI Thesaurus) and the W3C **Web Ontology Language (OWL 2)**—require richer constructors for roles, individuals, and cardinality constraints. Description Logics use a standardized naming convention where each letter denotes a specific extension to $\mathcal{ALC}$.

**Definition 2.8 (Expressive DL Extensions Beyond $\mathcal{ALC}$).**
Let $\Sigma = (N_C, N_R, N_I)$ be a signature, $R, S \in N_R$ be role names, $C$ be a concept, $a \in N_I$ be an individual, and $n \in \mathbb{N}$ be a non-negative integer.
1. **Transitive Roles ($\mathcal{S}$):** A role $R$ can be declared transitive via a role axiom $\text{Trans}(R)$, requiring $R^{\mathcal{I}}$ to be a transitive relation: if $(x, y) \in R^{\mathcal{I}}$ and $(y, z) \in R^{\mathcal{I}}$, then $(x, z) \in R^{\mathcal{I}}$. (By convention, $\mathcal{S}$ stands for $\mathcal{ALC}$ extended with transitive roles.)
2. **Role Hierarchies ($\mathcal{H}$):** A **Role Inclusion Axiom (RIA)** $R \sqsubseteq S$ states that $R^{\mathcal{I}} \subseteq S^{\mathcal{I}}$ in every model $\mathcal{I}$. A finite set of role axioms forms an **RBox** $\mathcal{R}$.
3. **Inverse Roles ($\mathcal{I}$):** For any role $R$, its inverse $R^-$ is a role with semantics
   $$
(R^-)^{\mathcal{I}} = \{ (y, x) \in \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}} \mid (x, y) \in R^{\mathcal{I}} \}.
$$
4. **Nominals ($\mathcal{O}$):** For an individual $a \in N_I$, the nominal $\{a\}$ is a concept representing the singleton set containing $a$:
   $$
\{a\}^{\mathcal{I}} = \{ a^{\mathcal{I}} \}.
$$
5. **Qualified Number Restrictions ($\mathcal{Q}$):** Concepts of the form $(\ge n\, R.C)$ (*at-least restriction*) and $(\le n\, R.C)$ (*at-most restriction*) restrict the cardinality of $R$-successors in $C$:
   $$
\begin{aligned}
   (\ge n\, R.C)^{\mathcal{I}} &= \{ x \in \Delta^{\mathcal{I}} \mid |\{ y \in \Delta^{\mathcal{I}} \mid (x, y) \in R^{\mathcal{I}} \text{ and } y \in C^{\mathcal{I}} \}| \ge n \} \\
   (\le n\, R.C)^{\mathcal{I}} &= \{ x \in \Delta^{\mathcal{I}} \mid |\{ y \in \Delta^{\mathcal{I}} \mid (x, y) \in R^{\mathcal{I}} \text{ and } y \in C^{\mathcal{I}} \}| \le n \}
   \end{aligned}
$$
   (When $C$ is restricted to $\top$, these are called *unqualified* number restrictions, denoted $\mathcal{N}$.)

Combining these letters yields a hierarchy of expressive DLs:
- $\mathcal{SHOIQ}$: $\mathcal{ALC}$ + transitive roles ($\mathcal{S}$) + role hierarchies ($\mathcal{H}$) + nominals ($\mathcal{O}$) + inverse roles ($\mathcal{I}$) + qualified number restrictions ($\mathcal{Q}$).
- $\mathcal{SHOIN}$: the unqualified counterpart of $\mathcal{SHOIQ}$, which forms the logical foundation of **OWL DL** (OWL 1).
- $\mathcal{SROIQ}$: extends $\mathcal{SHOIQ}$ with complex role inclusion chains (e.g., $R \circ S \sqsubseteq T$, denoted $\mathcal{R}$), local reflexivity ($\exists R.\text{Self}$), disjoint roles, and universal role, forming the logical foundation of **OWL 2 DL**.

**Example 2.7 (Hospital Ontology in $\mathcal{SHOIQ}$).**
Each extension in Definition 2.8 unlocks natural clinical statements that cannot be expressed in $\mathcal{ALC}$ alone:
- **Transitive Role ($\mathcal{S}$):** If we add a role `locatedIn` for anatomical structures, $\text{Trans}(\text{locatedIn})$ ensures that if a lesion is located in the left lung and the left lung is located in the thorax, the lesion is located in the thorax.
- **Role Hierarchy ($\mathcal{H}$):** $\text{hasPrimarySymptom} \sqsubseteq \text{hasSymptom}$ states that every pair $(x, y)$ linked by `hasPrimarySymptom` is also linked by `hasSymptom`.
- **Inverse Role ($\mathcal{I}$):** $\exists \text{treatedBy}^-.\text{Patient}$ describes individuals (e.g., physicians) who treat at least one patient.
- **Nominal ($\mathcal{O}$):** $\text{Disease} \sqcap \exists \text{diagnosedWith}^-.\{\text{alice}\}$ describes the set of diseases that `alice` specifically has been diagnosed with.
- **Qualified Number Restriction ($\mathcal{Q}$):** $\text{Patient} \sqcap (\ge 2\, \text{hasSymptom}.\text{Symptom})$ describes patients exhibiting at least two distinct symptoms, while $(\le 1\, \text{treatedBy}.\text{Physician})$ describes patients treated by at most one physician.

Note that unrestricted combinations of these features can compromise decidability. In particular, $\mathcal{SHOIQ}$ and $\mathcal{SROIQ}$ impose a **regularity restriction** on role hierarchies and prohibit number restrictions on non-simple (e.g., transitive) roles to preserve decidability (specifically, $\text{NExpTime}$-complete for $\mathcal{SHOIQ}$ and $\text{2NExpTime}$-complete for $\mathcal{SROIQ}$).

---

## 2.7 Summary & Exercises

### Chapter Summary
- A **signature** $\Sigma = (N_C, N_R, N_I)$ partitions vocabulary symbols into atomic concepts, roles, and individuals (Def. 2.1).
- **$\mathcal{ALC}$** builds complex concepts from atomic concepts, $\top$, $\bot$, negation ($\neg$), conjunction ($\sqcap$), disjunction ($\sqcup$), existential restriction ($\exists R.C$), and value restriction ($\forall R.C$) (Def. 2.2).
- A **crisp interpretation** $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ maps concepts to subsets of $\Delta^{\mathcal{I}}$ and roles to binary relations on $\Delta^{\mathcal{I}}$ (Def. 2.3).
- A **Knowledge Base** $\mathcal{K} = (\mathcal{T}, \mathcal{A})$ separates terminological axioms (GCIs $C \sqsubseteq D$ and equivalences $C \equiv D$, Def. 2.4) from assertional facts ($C(a)$ and $R(a, b)$, Def. 2.5), forming models (Def. 2.6) interpreted under the **Open-World Assumption (OWA)** (§2.4.3).
- The five **classical reasoning tasks**—KB satisfiability, concept satisfiability, subsumption, equivalence, and instance checking (Def. 2.7)—all reduce to KB unsatisfiability (Prop. 2.2).
- Expressive extensions ($\mathcal{H}, \mathcal{S}, \mathcal{I}, \mathcal{O}, \mathcal{Q}, \mathcal{R}$) yield $\mathcal{SHOIQ}$ and $\mathcal{SROIQ}$ (Def. 2.8), the formal backbones of OWL DL and OWL 2 DL.

In Chapter 3, we will examine why crisp binary membership ($\chi_A(x) \in \{0, 1\}$) is inadequate for graded clinical and real-world concepts—such as *HighFever* or *SevereSymptom*—and how **Fuzzy Description Logics** replace $\{0, 1\}$ with truth degrees in $[0, 1]$.

---

### Exercises

**Exercise 2.1 (Syntax and Translation).**
Using the Hospital signature $\Sigma_{\text{hosp}}$ from Example 2.1, write $\mathcal{ALC}$ concept descriptions for each of the following:
1. A physician who treats at least one patient diagnosed with a viral infection. (Hint: use $\exists \text{treatedBy}$ only if you have inverse roles; otherwise, express *a patient treated by a physician* instead, or explain why $\mathcal{ALC}$ without $\mathcal{I}$ cannot reverse `treatedBy`!)
2. A patient who has a fever, has no cough, and is treated only by physicians.
3. A disease that is neither a viral infection nor a bacterial infection.

**Exercise 2.2 (Semantic Evaluation).**
Consider the crisp interpretation $\mathcal{I}$ from Example 2.3, with $\Delta^{\mathcal{I}} = \{p_1, p_2, d_1, s_1, s_2, v_1\}$. Compute the exact set extensions under $\mathcal{I}$ for:
1. $(\exists \text{hasSymptom}.\text{Fever} \sqcap \neg \exists \text{hasSymptom}.\text{Cough})^{\mathcal{I}}$
2. $(\forall \text{hasSymptom}.\text{Fever})^{\mathcal{I}}$
3. $(\text{Patient} \sqcup \text{Physician})^{\mathcal{I}} \cap (\exists \text{treatedBy}.\top)^{\mathcal{I}}$

**Exercise 2.3 (Open-World Assumption).**
In Example 2.5, $\mathcal{K}_{\text{hosp}}$ states `Patient(bob)` and `treatedBy(bob, dr_smith)`, with no `diagnosedWith` assertions for `bob`.
1. Show that $\mathcal{K}_{\text{hosp}} \not\models (\exists \text{diagnosedWith}.\text{Disease})(\text{bob})$ by exhibiting a model $\mathcal{I}_1 \models \mathcal{K}_{\text{hosp}}$ where $\text{bob}^{\mathcal{I}_1} \notin (\exists \text{diagnosedWith}.\text{Disease})^{\mathcal{I}_1}$.
2. Show that $\mathcal{K}_{\text{hosp}} \not\models (\forall \text{diagnosedWith}.\bot)(\text{bob})$ by exhibiting a model $\mathcal{I}_2 \models \mathcal{K}_{\text{hosp}}$ where $\text{bob}^{\mathcal{I}_2} \in (\exists \text{diagnosedWith}.\text{Disease})^{\mathcal{I}_2}$.

**Exercise 2.4 (Reduction to KB Unsatisfiability).**
Using Proposition 2.2, write down the exact augmented Knowledge Base whose unsatisfiability proves:
1. $\mathcal{K}_{\text{hosp}} \models \text{CriticalCase} \sqsubseteq \text{Patient}$
2. $\mathcal{K}_{\text{hosp}} \models (\exists \text{hasSymptom}.\text{Symptom})(\text{alice})$

**Exercise 2.5 (Vacuous Truth and Role Axioms).**
Prove or disprove the following claim: *For any $\mathcal{ALC}$ concepts $C, D$ and role $R \in N_R$, if $\mathcal{I} \models C \sqsubseteq D$, then $\mathcal{I} \models \forall R.C \sqsubseteq \forall R.D$.*
What about $\exists R.C \sqsubseteq \exists R.D$? Provide a formal proof for each valid claim and a counterexample if false.

**Exercise 2.6 (Expressive Extensions).**
For each clinical statement below, identify the *minimal* DL extension letter(s) from $\{\mathcal{H}, \mathcal{S}, \mathcal{I}, \mathcal{O}, \mathcal{Q}\}$ needed beyond $\mathcal{ALC}$, and write the corresponding axiom or concept:
1. Every patient is treated by at least two physicians.
2. `hasSymptom` is a sub-role of `hasClinicalFinding`.
3. Every physician who treats `alice` is a specialist.

---

[← Previous: Chapter 1](./chapter-01-from-crisp-to-intuitionistic-fuzzy-sets.md) | [Table of Contents](./README.md) | [Next: Chapter 3 →](./chapter-03-fuzzy-description-logics.md)
