# Chapter 1: From Crisp Sets to Intuitionistic Fuzzy Sets

## Learning Objectives

By the end of this chapter, you should be able to:

1. Formalize classical (crisp) sets via characteristic functions over a universe of discourse and articulate their limitations when modeling vagueness and incomplete evidence.
2. Define Zadeh's fuzzy sets, membership functions, $\alpha$-cuts, and supports, and prove the nestedness property of $\alpha$-cuts.
3. Define Atanassov's intuitionistic fuzzy sets (IFSs), explain the roles of membership $\mu_A(x)$, non-membership $\nu_A(x)$, and the hesitation margin $\pi_A(x)$, and distinguish epistemic indeterminacy from graded vagueness.
4. Construct the intuitionistic fuzzy value (IFV) lattice $(L^*, \le_{L^*})$, prove that it forms a complete lattice, and apply the score function $S$ and accuracy function $H$ to rank IFVs.
5. Formulate and apply intuitionistic fuzzy negations $N^*$, $t$-norms $T^*$, $t$-conorms $S^*$, and implications $I^*$ (including Zadeh/min–max, Łukasiewicz, Product, Kleene–Dienes, and Gödel families) to combine uncertain evidence from multiple sources.

---

## 1.1 Classical (Crisp) Sets and Their Limitations

Mathematical modeling of categories begins with a fixed domain of objects under consideration. Before we can classify objects as belonging or not belonging to a category, we must specify the collection of all candidate objects.

**Definition 1.1 (Universe of Discourse).**  
A *universe of discourse* (or *domain*), denoted $X$, is a non-empty set of all elements (objects, individuals, or states) relevant to a given context or problem. An arbitrary element of $X$ is typically denoted $x \in X$.

In classical set theory, membership in a subset $A \subseteq X$ is an all-or-nothing property: every element $x \in X$ either belongs to $A$ or does not belong to $A$, with no intermediate grade and no room for doubt.

**Definition 1.2 (Crisp Set and Characteristic Function).**  
Let $X$ be a universe of discourse. A *crisp set* (or *classical set*) $A \subseteq X$ is uniquely determined by its *characteristic function* (or *indicator function*) $\chi_A : X \to \{0, 1\}$, defined for every $x \in X$ by

$$
\chi_A(x) = \begin{cases}
1, & \text{if } x \in A, \\
0, & \text{if } x \notin A.
\end{cases}
$$

Here, $\chi_A(x) = 1$ indicates full membership in $A$, and $\chi_A(x) = 0$ indicates complete non-membership in $A$.

**Example 1.1 (Clinical Fever Threshold).**  
Consider a hospital triage system where the universe of discourse $X$ is the set of all patients admitted to an emergency department, and let $T(x) \in \mathbb{R}$ denote the measured core body temperature (in $^\circ\text{C}$) of patient $x \in X$. A standard crisp clinical rule defines the crisp set $\text{Fever} \subseteq X$ using a rigid cutoff of $38.0^\circ\text{C}$:

$$
\chi_{\text{Fever}}(x) = \begin{cases}
1, & \text{if } T(x) \ge 38.0, \\
0, & \text{if } T(x) < 38.0.
\end{cases}
$$

Under this crisp model, a patient with $T(x_1) = 38.0^\circ\text{C}$ is classified identically to a patient with $T(x_2) = 40.5^\circ\text{C}$ ($\chi_{\text{Fever}}(x_1) = \chi_{\text{Fever}}(x_2) = 1$), while a patient with $T(x_3) = 37.9^\circ\text{C}$ is classified as completely non-febrile ($\chi_{\text{Fever}}(x_3) = 0$). A $0.1^\circ\text{C}$ difference—smaller than the calibration error of many clinical thermometers—triggers a discontinuous jump from $0$ to $1$.

This example illustrates a fundamental limitation of crisp sets: natural categories such as *fever*, *high risk*, *tall*, or *nearby obstacle* exhibit **gradual boundaries** (vagueness), not sharp thresholds.

---

## 1.2 Fuzzy Sets: Gradual Membership

To model gradual transitions between membership and non-membership, Lotfi A. Zadeh (1965) generalized the codomain of the characteristic function from the two-element set $\{0, 1\}$ to the closed unit interval $[0, 1]$.

**Definition 1.3 (Fuzzy Set and Membership Function).**  
Let $X$ be a universe of discourse. A *fuzzy set* $A$ in $X$ is a set of ordered pairs

$$
A = \{ (x, \mu_A(x)) \mid x \in X \},
$$

where $\mu_A : X \to [0, 1]$ is the *membership function* of $A$. For each $x \in X$, the value $\mu_A(x) \in [0, 1]$ is called the *degree of membership* (or *membership grade*) of $x$ in $A$.

Notice that every crisp set $A \subseteq X$ is a special case of a fuzzy set whose membership function takes values only in $\{0, 1\}$, i.e., $\mu_A(x) = \chi_A(x)$.

**Example 1.2 (Gradual Clinical Fever Assessment).**  
Returning to the universe $X$ of emergency-department patients in Example 1.1, we may model the fuzzy set $\text{Fever}$ using a piecewise-linear (ramp) membership function based on temperature $T(x)$:

$$
\mu_{\text{Fever}}(x) = \begin{cases}
0, & \text{if } T(x) \le 37.2, \\
\dfrac{T(x) - 37.2}{38.8 - 37.2}, & \text{if } 37.2 < T(x) < 38.8, \\
1, & \text{if } T(x) \ge 38.8.
\end{cases}
$$

Now, a patient with $T(x_3) = 37.9^\circ\text{C}$ has $\mu_{\text{Fever}}(x_3) = \frac{37.9 - 37.2}{1.6} = 0.4375$, a patient with $T(x_1) = 38.0^\circ\text{C}$ has $\mu_{\text{Fever}}(x_1) = 0.50$, and a patient with $T(x_2) = 40.5^\circ\text{C}$ has $\mu_{\text{Fever}}(x_2) = 1.0$. The discontinuous jump disappears, and severity is preserved.

To connect fuzzy sets back to crisp sets—for instance, when a decision system must trigger an alert above a chosen confidence threshold—we use $\alpha$-cuts and supports.

**Definition 1.4 ($\alpha$-Cut and Support of a Fuzzy Set).**  
Let $A$ be a fuzzy set in a universe of discourse $X$ with membership function $\mu_A : X \to [0, 1]$, and let $\alpha \in [0, 1]$.
1. The *$\alpha$-cut* (or *$\alpha$-level set*) of $A$, denoted $A_\alpha$, is the crisp subset of $X$ defined by
   $$
   A_\alpha = \{ x \in X \mid \mu_A(x) \ge \alpha \}.
   
$$
   The *strong $\alpha$-cut*, denoted $A_{\alpha+}$, is defined by $A_{\alpha+} = \{ x \in X \mid \mu_A(x) > \alpha \}$.
2. The *support* of $A$, denoted $\operatorname{supp}(A)$, is the crisp subset of $X$ consisting of all elements with strictly positive membership:
   $$
   \operatorname{supp}(A) = A_{0+} = \{ x \in X \mid \mu_A(x) > 0 \}.
   
$$

**Proposition 1.1 (Nestedness of $\alpha$-Cuts).**  
*Let $A$ be a fuzzy set in $X$. For any $\alpha_1, \alpha_2 \in [0, 1]$, if $\alpha_1 \le \alpha_2$, then $A_{\alpha_2} \subseteq A_{\alpha_1}$.*

*Proof.*  
Let $x \in A_{\alpha_2}$. By Definition 1.4, $\mu_A(x) \ge \alpha_2$. Since $\alpha_1 \le \alpha_2$, transitivity of the standard order $\le$ on $\mathbb{R}$ yields $\mu_A(x) \ge \alpha_1$. Therefore, $x \in A_{\alpha_1}$, establishing $A_{\alpha_2} \subseteq A_{\alpha_1}$. $\blacksquare$

In Example 1.2, the $0.5$-cut $\text{Fever}_{0.5}$ consists of all patients with $T(x) \ge 38.0^\circ\text{C}$, while the support $\operatorname{supp}(\text{Fever})$ consists of all patients with $T(x) > 37.2^\circ\text{C}$.

---

## 1.3 Intuitionistic Fuzzy Sets: Membership, Non-Membership, and Hesitation

In Zadeh's fuzzy set theory, assigning a membership degree $\mu_A(x)$ automatically fixes the degree of non-membership to $1 - \mu_A(x)$. This implicit complement rule works well when uncertainty is purely due to *vagueness* (e.g., a known temperature of $38.0^\circ\text{C}$ falling in the transition zone of fever). However, it fails when we face **incomplete, noisy, or conflicting evidence**.

Suppose a physician must evaluate whether a patient has a viral infection $A$ without a blood test:
- **Case 1 (Balanced conflicting evidence):** Two rapid tests were run; one is moderately positive and one is moderately negative, giving $\mu_A(x) = 0.5$ and non-membership $0.5$.
- **Case 2 (Total lack of evidence):** No diagnostic test has been performed yet, and the patient is asymptomatic. We have zero evidence for $A$ ($\mu_A(x) = 0$) and zero evidence against $A$ (non-membership $0$), or perhaps only weak preliminary evidence ($\mu_A(x) = 0.2$, non-membership $0.1$).

A standard fuzzy set cannot represent $\mu_A(x) = 0.2$ alongside non-membership $0.1$, because it forces non-membership to be $1 - 0.2 = 0.8$. To decouple support *for* membership from support *against* membership, Krassimir T. Atanassov (1986) introduced **intuitionistic fuzzy sets**.

**Definition 1.5 (Intuitionistic Fuzzy Set).**  
Let $X$ be a universe of discourse. An *intuitionistic fuzzy set* (IFS) $A$ in $X$ is an object of the form

$$
A = \{ (x, \mu_A(x), \nu_A(x)) \mid x \in X \},
$$

where $\mu_A : X \to [0, 1]$ and $\nu_A : X \to [0, 1]$ are functions assigning to each $x \in X$ a *degree of membership* $\mu_A(x)$ and a *degree of non-membership* $\nu_A(x)$, respectively, subject to the consistency constraint

$$
0 \le \mu_A(x) + \nu_A(x) \le 1 \quad \text{for all } x \in X.
$$

Because $\mu_A(x) + \nu_A(x)$ need not equal $1$, there is a residual gap representing the degree to which we are uncertain whether $x$ belongs to $A$ or not.

**Definition 1.6 (Hesitation Margin / Indeterminacy Degree).**  
Let $A$ be an intuitionistic fuzzy set in $X$. For each $x \in X$, the *hesitation margin* (also called the *intuitionistic fuzzy index* or *indeterminacy degree*) of $x$ with respect to $A$, denoted $\pi_A(x)$, is defined by

$$
\pi_A(x) = 1 - \mu_A(x) - \nu_A(x).
$$

By Definition 1.5, $0 \le \pi_A(x) \le 1$ for every $x \in X$, and $\mu_A(x) + \nu_A(x) + \pi_A(x) = 1$.

When $\pi_A(x) = 0$ for all $x \in X$, we have $\nu_A(x) = 1 - \mu_A(x)$, so the IFS reduces to an ordinary fuzzy set. When $\mu_A(x) \in \{0, 1\}$ and $\pi_A(x) = 0$ for all $x \in X$, it reduces to a crisp set.

**Example 1.3 (Autonomous Vehicle Obstacle Detection Under Occlusion).**  
Consider an autonomous vehicle perceiving regions $x \in X$ of the roadway ahead using a LiDAR sensor and a forward-facing camera. Let $\text{Obstacle}$ be an IFS representing whether region $x$ contains a physical obstacle:
- **Clear unobstructed road ($x_1$):** Both LiDAR returns and camera segmentation agree the lane is empty: $\mu_{\text{Obstacle}}(x_1) = 0.02$, $\nu_{\text{Obstacle}}(x_1) = 0.95$, leaving hesitation $\pi_{\text{Obstacle}}(x_1) = 0.03$.
- **Visible pedestrian ($x_2$):** Strong LiDAR cluster and high-confidence camera bounding box: $\mu_{\text{Obstacle}}(x_2) = 0.92$, $\nu_{\text{Obstacle}}(x_2) = 0.03$, with $\pi_{\text{Obstacle}}(x_2) = 0.05$.
- **Dense fog / partial occlusion ($x_3$):** A parked delivery truck partially blocks the camera view and fog scatters LiDAR beams. The system has weak evidence of an obstacle ($\mu_{\text{Obstacle}}(x_3) = 0.30$) and weak evidence that the space is free ($\nu_{\text{Obstacle}}(x_3) = 0.15$). The hesitation margin is $\pi_{\text{Obstacle}}(x_3) = 1 - 0.30 - 0.15 = 0.55$.

A classical fuzzy set would force $\nu_{\text{Obstacle}}(x_3) = 0.70$, falsely asserting $70\%$ confidence that the occluded region is *empty*—a dangerous misclassification for motion planning. Explicitly tracking $\pi_{\text{Obstacle}}(x_3) = 0.55$ signals the planner to slow down and gather more sensor frames.

```mermaid
flowchart LR
    subgraph Crisp["Crisp Set (Definition 1.2)"]
        C1["x in X"] --> C2["chi_A(x) in {0, 1}"]
        C2 --> C3["No vagueness, no hesitation"]
    end

    subgraph Fuzzy["Fuzzy Set (Definition 1.3)"]
        F1["x in X"] --> F2["mu_A(x) in [0, 1]"]
        F2 --> F3["nu_A(x) = 1 - mu_A(x) forced"]
        F3 --> F4["Models vagueness, pi_A(x) = 0"]
    end

    subgraph IFS["Intuitionistic Fuzzy Set (Definitions 1.5 & 1.6)"]
        I1["x in X"] --> I2["mu_A(x) in [0, 1] and nu_A(x) in [0, 1]"]
        I2 --> I3["mu_A(x) + nu_A(x) <= 1"]
        I3 --> I4["pi_A(x) = 1 - mu_A(x) - nu_A(x)"]
        I4 --> I5["Models vagueness AND epistemic hesitation"]
    end

    Crisp -->|"Generalize {0,1} to [0,1]"| Fuzzy
    Fuzzy -->|"Decouple nu_A from 1 - mu_A"| IFS
```

---

## 1.4 The Intuitionistic Fuzzy Value Lattice $L^*$ and Ranking Functions

For a fixed element $x \in X$ and an IFS $A$, the pair $(\mu_A(x), \nu_A(x))$ encapsulates the complete truth–falsity–hesitation state at $x$. To manipulate these pairs algebraically and logically, we study the space of all such pairs.

Before formalizing this space, recall two standard order-theoretic notions:
- A *partial order* on a set $P$ is a binary relation $\le$ on $P$ that is *reflexive* ($a \le a$), *antisymmetric* ($a \le b$ and $b \le a \implies a = b$), and *transitive* ($a \le b$ and $b \le c \implies a \le c$). The pair $(P, \le)$ is called a *partially ordered set* (*poset*).
- A *complete lattice* is a poset $(P, \le)$ in which every subset $Y \subseteq P$ has both a greatest lower bound (*infimum* or *meet*, $\sqcap Y$) and a least upper bound (*supremum* or *join*, $\bigsqcup Y$) in $P$. In particular, a complete lattice has a *top element* $1_P = \bigsqcup P$ and a *bottom element* $0_P = \sqcap P$.

**Definition 1.7 (Intuitionistic Fuzzy Value Lattice $L^*$).**  
The set of all *intuitionistic fuzzy values* (IFVs), denoted $L^*$, is defined by

$$
L^* = \{ (\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1 \}.
$$

We equip $L^*$ with the binary relation $\le_{L^*}$ defined for any $(\mu_1, \nu_1), (\mu_2, \nu_2) \in L^*$ by

$$
(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2) \iff \mu_1 \le \mu_2 \text{ and } \nu_1 \ge \nu_2.
$$

The *meet* ($\sqcap_{L^*}$) and *join* ($\sqcup_{L^*}$) of two elements in $L^*$ are defined by

$$
(\mu_1, \nu_1) \sqcap_{L^*} (\mu_2, \nu_2) = (\min(\mu_1, \mu_2), \max(\nu_1, \nu_2)),
$$

$$
(\mu_1, \nu_1) \sqcup_{L^*} (\mu_2, \nu_2) = (\max(\mu_1, \mu_2), \min(\nu_1, \nu_2)).
$$

The *top element* and *bottom element* of $L^*$ are $1_{L^*} = (1, 0)$ and $0_{L^*} = (0, 1)$, respectively.

Intuitively, $(\mu_1, \nu_1) \le_{L^*} (\mu_2, \nu_2)$ means that $(\mu_2, \nu_2)$ is *at least as true* ($\mu_2 \ge \mu_1$) and *at most as false* ($\nu_2 \le \nu_1$) as $(\mu_1, \nu_1)$. Thus $(1, 0)$ represents absolute truth and $(0, 1)$ represents absolute falsity.

**Theorem 1.1 (Complete Lattice Structure of $(L^*, \le_{L^*})$).**  
*The structure $(L^*, \le_{L^*})$ is a complete lattice with top element $1_{L^*} = (1, 0)$ and bottom element $0_{L^*} = (0, 1)$. For any non-empty subset $Y = \{ (\mu_i, \nu_i) \mid i \in J \} \subseteq L^*$, its infimum and supremum are given by*

$$
\sqcap_{L^*} Y = \left( \inf_{i \in J} \mu_i, \; \sup_{i \in J} \nu_i \right) \quad \text{and} \quad \bigsqcup_{L^*} Y = \left( \sup_{i \in J} \mu_i, \; \inf_{i \in J} \nu_i \right).
$$

*Proof.*  
First, $\le_{L^*}$ is a partial order on $L^*$ because it is the componentwise product of the standard partial order $\le$ on $[0, 1]$ and its dual $\ge$ on $[0, 1]$; reflexivity, antisymmetry, and transitivity follow immediately from those of $\le$ on $\mathbb{R}$.

Next, let $Y = \{ (\mu_i, \nu_i) \mid i \in J \} \subseteq L^*$ be non-empty. Since $\mu_i, \nu_i \in [0, 1]$ for all $i \in J$, both $\alpha = \inf_{i \in J} \mu_i$ and $\beta = \sup_{i \in J} \nu_i$ exist in $[0, 1]$. We must verify that $(\alpha, \beta) \in L^*$, i.e., $\alpha + \beta \le 1$. For every $i \in J$, we have $\alpha \le \mu_i \le 1 - \nu_i$, so $\nu_i \le 1 - \alpha$. Taking the supremum over $i \in J$ gives $\beta = \sup_{i \in J} \nu_i \le 1 - \alpha$, hence $\alpha + \beta \le 1$ and $(\alpha, \beta) \in L^*$. By construction, $(\alpha, \beta) \le_{L^*} (\mu_i, \nu_i)$ for all $i \in J$, and if any $(\mu', \nu') \in L^*$ satisfies $(\mu', \nu') \le_{L^*} (\mu_i, \nu_i)$ for all $i \in J$, then $\mu' \le \inf_{i \in J} \mu_i = \alpha$ and $\nu' \ge \sup_{i \in J} \nu_i = \beta$, so $(\mu', \nu') \le_{L^*} (\alpha, \beta)$. Thus $(\alpha, \beta) = \sqcap_{L^*} Y$.

A dual argument shows that $(\gamma, \delta) = (\sup_{i \in J} \mu_i, \inf_{i \in J} \nu_i)$ satisfies $\delta \le \nu_i \le 1 - \mu_i$ for all $i \in J$, whence $\mu_i \le 1 - \delta$ and $\gamma \le 1 - \delta$, so $(\gamma, \delta) \in L^*$ and $(\gamma, \delta) = \bigsqcup_{L^*} Y$. Finally, for the empty subset $\emptyset \subseteq L^*$, $\sqcap_{L^*} \emptyset = (1, 0) = 1_{L^*}$ and $\bigsqcup_{L^*} \emptyset = (0, 1) = 0_{L^*}$, as every $(\mu, \nu) \in L^*$ satisfies $(0, 1) \le_{L^*} (\mu, \nu) \le_{L^*} (1, 0)$. Hence $(L^*, \le_{L^*})$ is a complete lattice. $\blacksquare$

```mermaid
flowchart TB
    Top["1_L* = (1, 0) : Full Truth, pi = 0"]
    Mid1["(0.6, 0.2) : Moderate Truth, pi = 0.2"]
    Mid2["(0.3, 0.1) : High Hesitation, pi = 0.6"]
    Mid3["(0.5, 0.5) : Balanced Conflict, pi = 0"]
    Bot["0_L* = (0, 1) : Full Falsity, pi = 0"]

    Top ---|"le_L* (mu increases, nu decreases)"| Mid1
    Top ---|"le_L*"| Mid2
    Top ---|"le_L*"| Mid3
    Mid1 ---|"le_L*"| Bot
    Mid2 ---|"le_L*"| Bot
    Mid3 ---|"le_L*"| Bot
```

Notice that $\le_{L^*}$ is only a **partial** order, not a total order. For example, $(0.6, 0.2)$ and $(0.5, 0.1)$ are incomparable under $\le_{L^*}$ because $0.6 > 0.5$ while $0.2 > 0.1$. In practical decision-making—such as ranking patients for urgent care—we often need a total ranking of IFVs. This is achieved using the score and accuracy functions.

**Definition 1.8 (Score Function and Accuracy Function).**  
Let $x = (\mu, \nu) \in L^*$ be an intuitionistic fuzzy value.
1. The *score function* $S : L^* \to [-1, 1]$ is defined by
   $$
   S(\mu, \nu) = \mu - \nu.
   
$$
2. The *accuracy function* $H : L^* \to [0, 1]$ is defined by
   $$
   H(\mu, \nu) = \mu + \nu = 1 - \pi,
   
$$
   where $\pi = 1 - \mu - \nu$ is the hesitation margin of $(\mu, \nu)$.

**Proposition 1.2 (Total Preorder Induced by Score and Accuracy).**  
*Define the binary relation $\preceq$ on $L^*$ for any $a = (\mu_1, \nu_1), b = (\mu_2, \nu_2) \in L^*$ by:*
- *$a \prec b$ if either $S(a) < S(b)$, or ($S(a) = S(b)$ and $H(a) < H(b)$);*
- *$a \sim b$ if $S(a) = S(b)$ and $H(a) = H(b)$ (equivalently, $a = b$);*
- *$a \preceq b$ if $a \prec b$ or $a \sim b$.*

*Then $\preceq$ is a total order on $L^*$ that extends $\le_{L^*}$ (i.e., $a \le_{L^*} b \implies a \preceq b$).*

*Proof.*  
The lexicographic order on $\mathbb{R}^2$ induced by the pair $(S(a), H(a))$ is a total preorder. Moreover, if $S(a) = S(b)$ and $H(a) = H(b)$, then $\mu_1 - \nu_1 = \mu_2 - \nu_2$ and $\mu_1 + \nu_1 = \mu_2 + \nu_2$; adding and subtracting these equations yields $\mu_1 = \mu_2$ and $\nu_1 = \nu_2$, so $a = b$. Hence $\preceq$ is antisymmetric and therefore a total order on $L^*$. Finally, if $a \le_{L^*} b$, then $\mu_1 \le \mu_2$ and $\nu_1 \ge \nu_2$, so $S(a) = \mu_1 - \nu_1 \le \mu_2 - \nu_2 = S(b)$. If $S(a) < S(b)$, then $a \prec b$; if $S(a) = S(b)$, then $\mu_2 - \mu_1 = \nu_2 - \nu_1$. Since $\mu_2 - \mu_1 \ge 0$ and $\nu_2 - \nu_1 \le 0$, both differences must be $0$, so $a = b$ and $a \preceq b$. $\blacksquare$

**Example 1.4 (Medical Triage Scoring).**  
Three patients $p_1, p_2, p_3$ are assessed for sepsis risk using an IFV $(\mu, \nu) \in L^*$ representing evidence for sepsis ($\mu$) and evidence against sepsis ($\nu$):
- $p_1$: $(0.60, 0.20) \implies S(p_1) = 0.40$, $H(p_1) = 0.80$ ($\pi = 0.20$).
- $p_2$: $(0.50, 0.10) \implies S(p_2) = 0.40$, $H(p_2) = 0.60$ ($\pi = 0.40$).
- $p_3$: $(0.70, 0.25) \implies S(p_3) = 0.45$, $H(p_3) = 0.95$ ($\pi = 0.05$).

Under $\le_{L^*}$, $p_1$ and $p_2$ are incomparable. Using Definition 1.8 and Proposition 1.2, $p_3$ has the highest score ($0.45$), so $p_3$ is ranked highest priority. Between $p_1$ and $p_2$, both have score $0.40$, but $p_1$ has higher accuracy ($0.80 > 0.60$, i.e., lower hesitation), so $p_2 \prec p_1 \prec p_3$.

---

## 1.5 Logical Connectives on $L^*$: Negation, $t$-Norms, $t$-Conorms, and Implications

To combine intuitionistic fuzzy assessments from multiple sensors, rules, or criteria, we generalize classical Boolean connectives ($\neg, \land, \lor, \to$) to operators on the complete lattice $L^*$.

**Definition 1.9 (Intuitionistic Fuzzy Negation $N^*$).**  
An *intuitionistic fuzzy negation* (IF negation) is a mapping $N^* : L^* \to L^*$ satisfying:
1. *(Boundary conditions)* $N^*(0_{L^*}) = 1_{L^*}$ and $N^*(1_{L^*}) = 0_{L^*}$;
2. *(Antitonicity)* For all $a, b \in L^*$, if $a \le_{L^*} b$, then $N^*(b) \le_{L^*} N^*(a)$.

An IF negation $N^*$ is *involutive* if $N^*(N^*(a)) = a$ for all $a \in L^*$. The *standard IF negation* $N^*_s : L^* \to L^*$ is defined by

$$
N^*_s(\mu, \nu) = (\nu, \mu).
$$

Clearly, $N^*_s(0, 1) = (1, 0)$, $N^*_s(1, 0) = (0, 1)$, $N^*_s$ reverses $\le_{L^*}$, and $N^*_s(N^*_s(\mu, \nu)) = (\mu, \nu)$, so $N^*_s$ is involutive. Moreover, the hesitation margin $\pi = 1 - \mu - \nu$ is preserved under $N^*_s$.

Next, we define generalized conjunctions and disjunctions on $L^*$.

**Definition 1.10 (Intuitionistic Fuzzy $t$-Norm $T^*$).**  
An *intuitionistic fuzzy $t$-norm* (IF $t$-norm) is a binary operation $T^* : L^* \times L^* \to L^*$ satisfying, for all $a, b, c \in L^*$:
1. *(Commutativity)* $T^*(a, b) = T^*(b, a)$;
2. *(Associativity)* $T^*(a, T^*(b, c)) = T^*(T^*(a, b), c)$;
3. *(Monotonicity)* If $a \le_{L^*} b$, then $T^*(a, c) \le_{L^*} T^*(b, c)$;
4. *(Boundary / Identity condition)* $T^*(a, 1_{L^*}) = a$.

Three standard IF $t$-norms for $a = (\mu_1, \nu_1)$ and $b = (\mu_2, \nu_2)$ in $L^*$ are:
- **Zadeh (Min–Max) IF $t$-norm:**
  $$
  T^*_{\min}((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\min(\mu_1, \mu_2), \, \max(\nu_1, \nu_2)).
  
$$
- **Łukasiewicz IF $t$-norm:**
  $$
  T^*_L((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\max(0, \mu_1 + \mu_2 - 1), \, \min(1, \nu_1 + \nu_2)).
  
$$
- **Product (Algebraic) IF $t$-norm:**
  $$
  T^*_P((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\mu_1 \mu_2, \, \nu_1 + \nu_2 - \nu_1 \nu_2).
  
$$

**Definition 1.11 (Intuitionistic Fuzzy $t$-Conorm $S^*$).**  
An *intuitionistic fuzzy $t$-conorm* (IF $t$-conorm) is a binary operation $S^* : L^* \times L^* \to L^*$ satisfying, for all $a, b, c \in L^*$:
1. *(Commutativity)* $S^*(a, b) = S^*(b, a)$;
2. *(Associativity)* $S^*(a, S^*(b, c)) = S^*(S^*(a, b), c)$;
3. *(Monotonicity)* If $a \le_{L^*} b$, then $S^*(a, c) \le_{L^*} S^*(b, c)$;
4. *(Boundary / Identity condition)* $S^*(a, 0_{L^*}) = a$.

The three standard IF $t$-conorms corresponding to Definition 1.10 are:
- **Zadeh (Max–Min) IF $t$-conorm:**
  $$
  S^*_{\max}((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\max(\mu_1, \mu_2), \, \min(\nu_1, \nu_2)).
  
$$
- **Łukasiewicz IF $t$-conorm:**
  $$
  S^*_L((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\min(1, \mu_1 + \mu_2), \, \max(0, \nu_1 + \nu_2 - 1)).
  
$$
- **Product (Probabilistic Sum) IF $t$-conorm:**
  $$
  S^*_P((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\mu_1 + \mu_2 - \mu_1 \mu_2, \, \nu_1 \nu_2).
  
$$

Let us verify that each of $T^*_L$, $T^*_P$, $S^*_L$, $S^*_P$ indeed maps $L^* \times L^*$ into $L^*$, and that they satisfy De Morgan duality.

**Theorem 1.2 (Well-Definedness and Duality of Standard IF $t$-Norms and $t$-Conorms).**  
*The operators $T^*_{\min}, T^*_L, T^*_P$ are valid IF $t$-norms on $L^*$, the operators $S^*_{\max}, S^*_L, S^*_P$ are valid IF $t$-conorms on $L^*$, and each pair $(T^*, S^*)$ satisfies De Morgan duality with respect to the standard negation $N^*_s$:*

$$
S^*(a, b) = N^*_s\big(T^*(N^*_s(a), N^*_s(b))\big) \quad \text{for all } a, b \in L^*.
$$

*Proof.*  
We verify closure in $L^*$ for $T^*_P$ and $T^*_L$ (closure for $T^*_{\min}$ is immediate from Theorem 1.1). Let $a = (\mu_1, \nu_1), b = (\mu_2, \nu_2) \in L^*$, so $\mu_i \le 1 - \nu_i$ for $i \in \{1, 2\}$.
- For $T^*_P$: $\mu_1 \mu_2 + (\nu_1 + \nu_2 - \nu_1 \nu_2) \le (1 - \nu_1)(1 - \nu_2) + \nu_1 + \nu_2 - \nu_1 \nu_2 = 1$. Thus $T^*_P(a, b) \in L^*$.
- For $T^*_L$: if $\mu_1 + \mu_2 - 1 \le 0$, then $\max(0, \mu_1 + \mu_2 - 1) + \min(1, \nu_1 + \nu_2) = \min(1, \nu_1 + \nu_2) \le 1$. If $\mu_1 + \mu_2 - 1 > 0$, then $\nu_1 + \nu_2 \le (1 - \mu_1) + (1 - \mu_2) = 2 - (\mu_1 + \mu_2) < 1$, so $\min(1, \nu_1 + \nu_2) = \nu_1 + \nu_2$, and the sum is $\mu_1 + \mu_2 - 1 + \nu_1 + \nu_2 = (\mu_1 + \nu_1) + (\mu_2 + \nu_2) - 1 \le 1 + 1 - 1 = 1$. Thus $T^*_L(a, b) \in L^*$.

For De Morgan duality, let $N^*_s(a) = (\nu_1, \mu_1)$ and $N^*_s(b) = (\nu_2, \mu_2)$. Applying $T^*_{\min}$ gives $(\min(\nu_1, \nu_2), \max(\mu_1, \mu_2))$, and applying $N^*_s$ swaps the components to $(\max(\mu_1, \mu_2), \min(\nu_1, \nu_2)) = S^*_{\max}(a, b)$. Identical component-swapping calculations yield $N^*_s(T^*_L(N^*_s(a), N^*_s(b))) = S^*_L(a, b)$ and $N^*_s(T^*_P(N^*_s(a), N^*_s(b))) = S^*_P(a, b)$. Since $N^*_s$ is an order-reversing involution on $L^*$, closure, commutativity, associativity, monotonicity, and boundary conditions of $S^*_{\max}, S^*_L, S^*_P$ follow directly from those of $T^*_{\min}, T^*_L, T^*_P$. $\blacksquare$

Finally, we formalize conditional reasoning on $L^*$ via intuitionistic fuzzy implications.

**Definition 1.12 (Intuitionistic Fuzzy Implication $I^*$).**  
An *intuitionistic fuzzy implication* (IF implication) is a binary operation $I^* : L^* \times L^* \to L^*$ satisfying, for all $a, b, c \in L^*$:
1. *(First-argument antitonicity)* If $a \le_{L^*} b$, then $I^*(b, c) \le_{L^*} I^*(a, c)$;
2. *(Second-argument monotonicity)* If $b \le_{L^*} c$, then $I^*(a, b) \le_{L^*} I^*(a, c)$;
3. *(Boundary conditions)* $I^*(0_{L^*}, b) = 1_{L^*}$, $I^*(a, 1_{L^*}) = 1_{L^*}$, and $I^*(1_{L^*}, 0_{L^*}) = 0_{L^*}$.

Three prominent IF implications for $a = (\mu_1, \nu_1)$ and $b = (\mu_2, \nu_2)$ in $L^*$ are:
- **Kleene–Dienes (Zadeh) IF Implication** (induced by $S^*_{\max}(N^*_s(a), b)$):
  $$
  I^*_{KD}((\mu_1, \nu_1), (\mu_2, \nu_2)) = (\max(\nu_1, \mu_2), \, \min(\mu_1, \nu_2)).
  
$$
- **Łukasiewicz IF Implication** (the residuum $\bigsqcup_{L^*} \{ z \in L^* \mid T^*_L(a, z) \le_{L^*} b \}$):
  $$
  I^*_L((\mu_1, \nu_1), (\mu_2, \nu_2)) = \big(\min(1, \, 1 - \mu_1 + \mu_2, \, 1 - \nu_2 + \nu_1), \; \max(0, \, \nu_2 - \nu_1)\big).
  
$$
- **Gödel IF Implication** (the residuum $\bigsqcup_{L^*} \{ z \in L^* \mid T^*_{\min}(a, z) \le_{L^*} b \}$):
  $$
  I^*_G((\mu_1, \nu_1), (\mu_2, \nu_2)) = \begin{cases}
  (1, 0), & \text{if } \mu_1 \le \mu_2 \text{ and } \nu_1 \ge \nu_2, \\
  (1 - \nu_2, \, \nu_2), & \text{if } \mu_1 \le \mu_2 \text{ and } \nu_1 < \nu_2, \\
  (\mu_2, \, 0), & \text{if } \mu_1 > \mu_2 \text{ and } \nu_1 \ge \nu_2, \\
  (\mu_2, \, \nu_2), & \text{if } \mu_1 > \mu_2 \text{ and } \nu_1 < \nu_2.
  \end{cases}
  
$$

Notice a key behavioral difference: for $I^*_L$ and $I^*_G$, whenever $a \le_{L^*} b$ (in particular, when $a = b$), we obtain $I^*(a, b) = (1, 0) = 1_{L^*}$, even in the presence of hesitation ($\pi > 0$). By contrast, $I^*_{KD}(a, a) = (\max(\nu_1, \mu_1), \min(\mu_1, \nu_1))$ does not equal $1_{L^*}$ unless $a \in \{0_{L^*}, 1_{L^*}\}$.

**Example 1.5 (Combining Two Diagnostic Sensors).**  
Suppose a clinical monitoring system fuses two independent diagnostic sensors for a patient $x$ to assess whether *both* elevated inflammation ($A$) and abnormal heart-rate variability ($B$) are present, or whether *at least one* is present, and evaluates the clinical rule "if $A$ then $B$." Let the sensor readings be:
$$
a = (\mu_A(x), \nu_A(x)) = (0.70, 0.15) \quad (\pi_A = 0.15),
$$
$$
b = (\mu_B(x), \nu_B(x)) = (0.50, 0.30) \quad (\pi_B = 0.20).
$$

We compute the combined IFVs under our three operator families:
1. **Conjunction ($A$ and $B$ via $T^*$):**
   - Zadeh: $T^*_{\min}(a, b) = (\min(0.70, 0.50), \max(0.15, 0.30)) = (0.50, 0.30)$, with $\pi = 0.20$.
   - Łukasiewicz: $T^*_L(a, b) = (\max(0, 0.70 + 0.50 - 1), \min(1, 0.15 + 0.30)) = (0.20, 0.45)$, with $\pi = 0.35$.
   - Product: $T^*_P(a, b) = (0.70 \times 0.50, \, 0.15 + 0.30 - 0.15 \times 0.30) = (0.35, 0.405)$, with $\pi = 0.245$.
2. **Disjunction ($A$ or $B$ via $S^*$):**
   - Zadeh: $S^*_{\max}(a, b) = (0.70, 0.15)$, with $\pi = 0.15$.
   - Łukasiewicz: $S^*_L(a, b) = (\min(1, 1.20), \max(0, -0.55)) = (1.00, 0.00)$, with $\pi = 0$.
   - Product: $S^*_P(a, b) = (0.70 + 0.50 - 0.35, \, 0.15 \times 0.30) = (0.85, 0.045)$, with $\pi = 0.105$.
3. **Implication (if $A$ then $B$ via $I^*$):**
   - Kleene–Dienes: $I^*_{KD}(a, b) = (\max(0.15, 0.50), \min(0.70, 0.30)) = (0.50, 0.30)$.
   - Łukasiewicz: $I^*_L(a, b) = (\min(1, 1 - 0.70 + 0.50, 1 - 0.30 + 0.15), \max(0, 0.30 - 0.15)) = (\min(1, 0.80, 0.85), 0.15) = (0.80, 0.15)$.
   - Gödel: Since $\mu_1 = 0.70 > 0.50 = \mu_2$ and $\nu_1 = 0.15 < 0.30 = \nu_2$, $I^*_G(a, b) = (0.50, 0.30)$.

This example highlights how the choice of operator reflects modeling assumptions: Zadeh's $T^*_{\min}$ is idempotent and non-interactive, Łukasiewicz's $T^*_L$ is stringent (penalizing partial evidence), and Product's $T^*_P$ models independent probabilistic reinforcement.

---

## 1.6 Chapter Summary

- **Crisp sets** (Definition 1.2) partition a universe of discourse $X$ via $\{0, 1\}$-valued characteristic functions $\chi_A$, which fail to capture gradual boundaries.
- **Fuzzy sets** (Definition 1.3) extend $\chi_A$ to $[0, 1]$-valued membership functions $\mu_A$, and can be projected back to nested crisp sets via **$\alpha$-cuts** $A_\alpha$ and **supports** $\operatorname{supp}(A)$ (Definition 1.4, Proposition 1.1).
- **Intuitionistic fuzzy sets** (Definition 1.5) decouple membership $\mu_A(x)$ and non-membership $\nu_A(x)$ subject to $\mu_A(x) + \nu_A(x) \le 1$, introducing the **hesitation margin** $\pi_A(x) = 1 - \mu_A(x) - \nu_A(x)$ (Definition 1.6) to represent epistemic indeterminacy.
- The space of intuitionistic fuzzy values **$L^*$** forms a **complete lattice** under $\le_{L^*}$ (Definition 1.7, Theorem 1.1), and can be totally ordered using the **score function** $S(\mu, \nu) = \mu - \nu$ and **accuracy function** $H(\mu, \nu) = \mu + \nu$ (Definition 1.8, Proposition 1.2).
- Logical operations on $L^*$ are governed by **IF negations** $N^*$ (Definition 1.9), **IF $t$-norms** $T^*$ (Definition 1.10), **IF $t$-conorms** $S^*$ (Definition 1.11), and **IF implications** $I^*$ (Definition 1.12), with standard Zadeh, Łukasiewicz, Product, Kleene–Dienes, and Gödel realizations.

---

## Exercises

**Exercise 1.1 (Crisp vs. Fuzzy vs. IFS Modeling).**  
An air-quality monitoring station measures $\text{PM}_{2.5}$ concentration $c(x)$ (in $\mu\text{g/m}^3$) at location $x \in X$.
1. Define a crisp set $\text{Unhealthy}$ using a threshold of $35.0\;\mu\text{g/m}^3$.
2. Define a continuous piecewise-linear fuzzy membership function $\mu_{\text{Unhealthy}}(x)$ that transitions from $0$ at $12.0\;\mu\text{g/m}^3$ to $1$ at $55.0\;\mu\text{g/m}^3$, and compute the $0.5$-cut.
3. Explain how an IFS $(\mu_{\text{Unhealthy}}(x), \nu_{\text{Unhealthy}}(x))$ can represent a malfunctioning sensor that has not been calibrated in six months, even when the raw reading is $c(x) = 40.0\;\mu\text{g/m}^3$.

**Exercise 1.2 ($\alpha$-Cuts and Fuzzy Recovery).**  
Let $A$ be a fuzzy set in $X$. Prove that for any $x \in X$,
$$
\mu_A(x) = \sup \{ \alpha \in [0, 1] \mid x \in A_\alpha \}.
$$

**Exercise 1.3 (Lattice Operations and Incomparability in $L^*$).**  
Consider the four IFVs $a = (0.65, 0.25)$, $b = (0.55, 0.15)$, $c = (0.70, 0.20)$, and $d = (0.50, 0.30)$.
1. Determine all pairs among $\{a, b, c, d\}$ that are comparable under $\le_{L^*}$.
2. Compute $a \sqcap_{L^*} b$, $a \sqcup_{L^*} b$, and $(a \sqcap_{L^*} b) \sqcup_{L^*} d$.
3. Rank $\{a, b, c, d\}$ in ascending order using the total order $\preceq$ induced by the score function $S$ and accuracy function $H$.

**Exercise 1.4 (Verification of $I^*_L$ Axioms).**  
Verify directly from Definition 1.12 that the Łukasiewicz IF implication $I^*_L$ maps $L^* \times L^*$ into $L^*$, satisfies $I^*_L(0_{L^*}, b) = 1_{L^*}$, $I^*_L(a, 1_{L^*}) = 1_{L^*}$, $I^*_L(1_{L^*}, 0_{L^*}) = 0_{L^*}$, and satisfies $I^*_L(a, a) = 1_{L^*}$ for every $a \in L^*$.

**Exercise 1.5 (Sensor Fusion with $T^*, S^*, I^*$).**  
Two radar units evaluate whether a maritime vessel $x$ is on a collision course: $a = (0.40, 0.20)$ and $b = (0.80, 0.10)$. Compute $T^*(a, b)$, $S^*(a, b)$, and $I^*(a, b)$ for:
1. Zadeh / Kleene–Dienes ($T^*_{\min}, S^*_{\max}, I^*_{KD}$);
2. Łukasiewicz ($T^*_L, S^*_L, I^*_L$);
3. Product ($T^*_P, S^*_P$) and Gödel ($I^*_G$).

**Exercise 1.6 (Hesitation Margin Under Standard Operations).**  
Let $a = (\mu_1, \nu_1)$ and $b = (\mu_2, \nu_2)$ in $L^*$ have hesitation margins $\pi_1$ and $\pi_2$, respectively. Express the hesitation margin of $T^*_P(a, b)$ in terms of $\mu_1, \mu_2, \nu_1, \nu_2$, and show that if $\pi_1 = \pi_2 = 0$, then the hesitation margin of $T^*_P(a, b)$ is also $0$.

---

[← Back to Table of Contents](./README.md) | [Next: Chapter 2 →](./chapter-02-classical-description-logics.md)
