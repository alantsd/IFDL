# Chapter 9: Real-World Applications and Case Studies

> **Learning Objectives**
> By the end of this chapter, you will be able to:
> 1. **Model** complex, high-stakes domains—including clinical triage, autonomous vehicle perception, and trust-aware recommendation—using expressive Intuitionistic Fuzzy Description Logics ($\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$ and $\mathcal{IF}$-$\mathcal{ALC}$).
> 2. **Translate** domain-specific sensor readings, clinical lab measurements, and user feedback into $L^*$-valued assertions $(\mu, \nu)$ that explicitly separate counter-evidence $\nu$ from epistemic hesitation $\pi = 1 - \mu - \nu$.
> 3. **Execute** step-by-step Best Intuitionistic Fuzzy Degree Bound ($\text{glb}$ and $\text{lub}$) derivations and apply the Score ($S$) and Accuracy ($H$) functions to drive actionable decisions.
> 4. **Design** an end-to-end engineering pipeline that serializes IFDL ontologies in OWL 2 / Turtle, applies tableau expansion and MILP optimization, and selects the appropriate DL fragment ($\mathcal{IF}$-$\mathcal{ALC}$, $\mathcal{IF}$-$\mathcal{EL}^{++}$, $\mathcal{IF}$-$\text{DL-Lite}$, or $\mathcal{IF}$-RL / $\mathcal{IF}$-Horn-$\mathcal{ALC}$) for production scale.

---

In Chapters 1 through 8, we built the mathematical, semantic, and algorithmic machinery of Intuitionistic Fuzzy Description Logic (IFDL): from the complete lattice $(L^*, \le_{L^*})$ and IF logical connectives $(T^*, S^*, N^*, I^*)$ in Chapter 1, to $\mathcal{IF}$-$\mathcal{ALC}$ and $\mathcal{IF}$-$\mathcal{SROIQ}(\mathbf{D})$ in Chapters 4–5, to Best Intuitionistic Fuzzy Degree Bounds (BIFB), tableau calculi, MILP reductions, and tractable fragments ($\mathcal{IF}$-$\mathcal{EL}^{++}$ and $\mathcal{IF}$-$\text{DL-Lite}$) in Chapters 6–7, and forward-chaining materialization via $\mathcal{IF}$-Datalog and semi-naive $T_{\mathcal{P}}$ fixpoint reasoning in Chapter 8.

This chapter bridges formal theory and production engineering. Through three end-to-end case studies—**clinical triage**, **autonomous vehicle sensor fusion**, and **trust-aware e-commerce recommendation**—we demonstrate *why* separating negative evidence $\nu$ from hesitation $\pi$ changes real-world system behavior, and *how* to compute exact BIFB bounds and deploy IFDL reasoners in practice.

---

## 9.1 Case Study 1: Clinical Triage and Differential Diagnosis

Emergency department (ED) triage is a textbook example of reasoning under simultaneous **vagueness**, **counter-evidence**, and **epistemic hesitation**. When a patient presents with acute respiratory distress and fever, clinicians must decide within minutes whether to initiate aggressive broad-spectrum sepsis protocols or wait for confirmatory microbiology (blood cultures, viral PCR panels) that take hours to return. A standard fuzzy DL collapses "pending blood culture" and "50% probability of bacterial infection" into the same scalar truth value $0.50$. In $\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$, pending tests naturally induce a wide hesitation margin $\pi$, signaling to the decision-support system that confirmatory testing is warranted—while high positive lower bounds on life-threatening conditions still trigger immediate intervention.

### 9.1.1 Ontology Signature and IF Concrete Domain

We model the clinical triage knowledge base $\mathcal{K}_{\text{clin}} = (\mathcal{T}_{\text{clin}}, \mathcal{R}_{\text{clin}}, \mathcal{A}_{\text{clin}})$ in $\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$ under **Łukasiewicz IF logic** $(T^*_{L}, S^*_{L}, N^*_s, I^*_{L})$, where:
$$
T^*_{L}\bigl((\mu_1,\nu_1), (\mu_2,\nu_2)\bigr) = \bigl(\max(0, \mu_1+\mu_2-1),\; \min(1, \nu_1+\nu_2)\bigr),
$$
$$
I^*_{L}\bigl((\mu_1,\nu_1), (\mu_2,\nu_2)\bigr) = \bigl(\min(1, \nu_1+\mu_2),\; \max(0, \mu_1+\nu_2-1)\bigr).
$$
Łukasiewicz IF logic is particularly well suited to clinical rule chaining because its implication yields linear, graded modus ponens constraints that translate directly into the MILP solver of Chapter 6.

We define the IF concrete domain $\mathbf{D}_{\text{clin}} = (\mathbb{R}, \Phi_{\text{clin}})$ with two crisp functional features (`hasTemp` in $^{\circ}\text{C}$ and `hasCRP` in $\text{mg/L}$) and two IF-datatype predicates:

1. **`SevereFever`** (on `hasTemp`, $t \in \mathbb{R}$):
   $$
\mu_{\text{SF}}(t) = \text{clamp}\!\left(\frac{t - 37.5}{2.0},\; 0,\; 1\right), \qquad \nu_{\text{SF}}(t) = \text{clamp}\!\left(\frac{39.0 - t}{2.0},\; 0,\; 1\right),
$$
   where $\text{clamp}(z, 0, 1) = \min(1, \max(0, z))$. Notice that for $t \in [37.5, 39.0]$, $\mu_{\text{SF}}(t) + \nu_{\text{SF}}(t) = \frac{39.0 - 37.5}{2.0} = 0.75 \le 1$, guaranteeing $(\mu_{\text{SF}}(t), \nu_{\text{SF}}(t)) \in L^*$ with a built-in borderline hesitation margin $\pi \ge 0.25$.

2. **`HighCRP`** (on `hasCRP`, $c \in \mathbb{R}_{\ge 0}$):
   $$
\mu_{\text{HC}}(c) = \text{clamp}\!\left(\frac{c - 20}{100},\; 0,\; 1\right), \qquad \nu_{\text{HC}}(c) = \text{clamp}\!\left(\frac{80 - c}{100},\; 0,\; 1\right).
$$
   For $c \in [20, 80]$, $\mu_{\text{HC}}(c) + \nu_{\text{HC}}(c) = 0.60 \le 1$, so $(\mu_{\text{HC}}(c), \nu_{\text{HC}}(c)) \in L^*$ everywhere.

We also employ the linguistic concentration modifier **`very`** from Chapter 5:
$$
m_{\text{very}}(\mu, \nu) = \bigl(\mu^2,\; 2\nu - \nu^2\bigr).
$$

### 9.1.2 Clinical IF-TBox, IF-RBox, and IF-ABox

The role hierarchy $\mathcal{R}_{\text{clin}}$ declares:
- $\text{Trans}(\text{hasComplication})$ (if $a$ has complication $b$ and $b$ has complication $c$, then $a$ has complication $c$),
- $\text{hasSymptom} \equiv \text{isSymptomOf}^-$ (inverse roles linking patients and clinical findings),
- `hasOrganDysfunction` and `hasImaging` as abstract roles.

The IF-TBox $\mathcal{T}_{\text{clin}}$ encodes three differential diagnoses (`Sepsis`, `BacterialPneumonia`, `ViralPneumonia`) together with positive diagnostic criteria and negative exclusion criteria:

1. **Sepsis Criteria:**
   $$
\bigl\langle m_{\text{very}}(\exists \text{hasTemp}.\text{SevereFever}) \sqcap \exists \text{hasCRP}.\text{HighCRP} \sqcap (\ge 2\;\text{hasOrganDysfunction}.\text{ImpairedOrgan}) \sqsubseteq \text{Sepsis},\; (0.70, 0.10) \bigr\rangle
$$
   $$
\bigl\langle \text{NegativeBloodCulture} \sqsubseteq \neg\text{Sepsis},\; (0.85, 0.05) \bigr\rangle
$$

2. **Bacterial Pneumonia Criteria:**
   $$
\bigl\langle \exists \text{hasTemp}.\text{SevereFever} \sqcap \exists \text{hasCRP}.\text{HighCRP} \sqcap \exists \text{hasImaging}.\text{LobarConsolidation} \sqsubseteq \text{BacterialPneumonia},\; (0.90, 0.05) \bigr\rangle
$$
   $$
\bigl\langle \text{PositiveViralPCR} \sqsubseteq \neg\text{BacterialPneumonia},\; (0.80, 0.10) \bigr\rangle
$$

3. **Viral Pneumonia Criteria:**
   $$
\bigl\langle \exists \text{hasTemp}.\text{SevereFever} \sqcap \exists \text{hasImaging}.\text{BilateralGGO} \sqsubseteq \text{ViralPneumonia},\; (0.85, 0.05) \bigr\rangle
$$
   $$
\bigl\langle \exists \text{hasCRP}.\text{HighCRP} \sqsubseteq \neg\text{ViralPneumonia},\; (0.75, 0.10) \bigr\rangle
$$

Now consider patient `pat_01` (a 68-year-old presenting with acute fever, elevated CRP, and two organ dysfunctions, while blood culture and viral PCR are still pending). The IF-ABox $\mathcal{A}_{\text{clin}}$ records:

- **Concrete Measurements:**
  - $\text{hasTemp}^{\mathcal{I}}(\text{pat\_01}) = 39.3^{\circ}\text{C}$, $\quad \text{hasCRP}^{\mathcal{I}}(\text{pat\_01}) = 100\,\text{mg/L}$.
- **Organ Dysfunction Assertions** (no other organ individuals are linked):
  - $\langle \text{hasOrganDysfunction}(\text{pat\_01}, \text{org\_renal}) \succeq (0.90, 0.05) \rangle$, $\quad \langle \text{ImpairedOrgan}(\text{org\_renal}) \succeq (0.95, 0.00) \rangle$
  - $\langle \text{hasOrganDysfunction}(\text{pat\_01}, \text{org\_resp}) \succeq (0.90, 0.05) \rangle$, $\quad \langle \text{ImpairedOrgan}(\text{org\_resp}) \succeq (0.95, 0.00) \rangle$
- **Chest X-Ray Imaging** (with local cardinality closure $(\le 1\;\text{hasImaging}.\top)(\text{pat\_01}) \succeq (1, 0)$):
  - $\langle \text{hasImaging}(\text{pat\_01}, \text{img\_xray}) \succeq (0.95, 0.00) \rangle$
  - $\langle \text{LobarConsolidation}(\text{img\_xray}) \succeq (0.90, 0.05) \rangle$
  - $\langle \text{BilateralGGO}(\text{img\_xray}) \preceq (0.20, 0.65) \rangle$ (radiologist notes absence of bilateral ground-glass opacities).
- **Pending Confirmatory Tests** (high hesitation $\pi$):
  - $\langle \text{NegativeBloodCulture}(\text{pat\_01}) \succeq (0.10, 0.80) \rangle$ (preliminary Gram stain shows no immediate rule-out, leaving $\nu_{\text{NBC}} \le 0.80$, $\pi$ up to $0.90$).
  - $\langle \text{PositiveViralPCR}(\text{pat\_01}) \succeq (0.05, 0.85) \rangle$ (viral PCR pending; weak clinical prior).

```mermaid
flowchart TD
    EHR["Patient EHR & Labs<br/>Temp = 39.3°C, CRP = 100 mg/L<br/>2 Organ Dysfunctions, Lobar X-Ray"]
    PEN["Pending Tests (High π)<br/>Blood Culture, Viral PCR"]
    MOD["IF-Datatypes & Hedges<br/>SevereFever(0.90, 0.00)<br/>very(SevereFever) = (0.81, 0.00)<br/>HighCRP(0.80, 0.00)"]
    KB["IF-SHIN(D) Reasoner<br/>(Łukasiewicz Logic + MILP)"]
    BIFB["BIFB Bounds (glb, lub)<br/>Sepsis: glb (0.65, 0.35) | lub (0.95, 0.05)<br/>BactPneu: glb (0.85, 0.15) | lub (1.00, 0.00)<br/>ViralPneu: glb (0.00, 1.00) | lub (0.25, 0.75)"]
    GATE{"Decision Gate<br/>Score S & Hesitation π"}
    ACT1["Immediate Broad-Spectrum<br/>Antibiotics & Sepsis Bundle"]
    ACT2["Order Confirmatory<br/>Blood Culture to Collapse π"]

    EHR --> MOD
    PEN --> KB
    MOD --> KB
    KB --> BIFB
    BIFB --> GATE
    GATE -->|"High S (BactPneu, Sepsis)"| ACT1
    GATE -->|"High π_lub-glb on Sepsis"| ACT2
```

### 9.1.3 Step-by-Step BIFB Derivation

We compute $\text{glb}(\mathcal{K}_{\text{clin}}, C(\text{pat\_01}))$ and $\text{lub}(\mathcal{K}_{\text{clin}}, C(\text{pat\_01}))$ for each of the three candidate diagnoses.

**Step 1: Evaluate Concrete and Relational Antecedents at `pat_01`.**
- **Fever:** $\mu_{\text{SF}}(39.3) = \frac{39.3 - 37.5}{2.0} = 0.90$, $\nu_{\text{SF}}(39.3) = 0.00$. Thus:
  $$
(\exists \text{hasTemp}.\text{SevereFever})^{\mathcal{I}}(\text{pat\_01}) = (0.90, 0.00).
$$
  Applying $m_{\text{very}}$:
  $$
m_{\text{very}}(0.90, 0.00) = (0.90^2,\; 2(0) - 0^2) = (0.81, 0.00).
$$
- **CRP:** $\mu_{\text{HC}}(100) = \frac{100 - 20}{100} = 0.80$, $\nu_{\text{HC}}(100) = 0.00$. Thus:
  $$
(\exists \text{hasCRP}.\text{HighCRP})^{\mathcal{I}}(\text{pat\_01}) = (0.80, 0.00).
$$
- **Organ Dysfunction ($\ge 2$):** For both `org_renal` and `org_resp`,
  $$
T^*_{L}\bigl((0.90, 0.05), (0.95, 0.00)\bigr) = \bigl(\max(0, 0.90+0.95-1),\; \min(1, 0.05+0.00)\bigr) = (0.85, 0.05).
$$
  Therefore, $(\ge 2\;\text{hasOrganDysfunction}.\text{ImpairedOrgan})^{\mathcal{I}}(\text{pat\_01}) \ge_{L^*} (0.85, 0.05)$.
- **Imaging:**
  $$
(\exists \text{hasImaging}.\text{LobarConsolidation})^{\mathcal{I}}(\text{pat\_01}) \ge_{L^*} T^*_{L}\bigl((0.95, 0.00), (0.90, 0.05)\bigr) = (0.85, 0.05).
$$
  Because $(\le 1\;\text{hasImaging}.\top)(\text{pat\_01}) \succeq (1, 0)$ restricts `pat_01` to the single imaging study `img_xray`, we also obtain an upper bound for `BilateralGGO`:
  $$
(\exists \text{hasImaging}.\text{BilateralGGO})^{\mathcal{I}}(\text{pat\_01}) \le_{L^*} T^*_{L}\bigl((1, 0), (0.20, 0.65)\bigr) = (0.20, 0.65).
$$

**Step 2: Differential Diagnosis 1 — `Sepsis(pat_01)`.**
1. *Antecedent conjunction $C_{\text{sep}}$:*
   $$
T^*_{L}\bigl((0.81, 0.00), (0.80, 0.00)\bigr) = (0.61, 0.00),
$$
   $$
T^*_{L}\bigl((0.61, 0.00), (0.85, 0.05)\bigr) = \bigl(\max(0, 0.61+0.85-1),\; 0.00+0.05\bigr) = (0.46, 0.05).
$$
   Thus, in every model $\mathcal{I} \models \mathcal{K}_{\text{clin}}$, we have $\mu_{C_{\text{sep}}} \ge 0.46$ and $\nu_{C_{\text{sep}}} \le 0.05$.
2. *Positive IF-GCI $\langle C_{\text{sep}} \sqsubseteq \text{Sepsis}, (0.70, 0.10) \rangle$:*
   Under $I^*_{L}$, $\min(1, \nu_{C_{\text{sep}}} + \mu_{\text{Sepsis}}) \ge 0.70$ and $\max(0, \mu_{C_{\text{sep}}} + \nu_{\text{Sepsis}} - 1) \le 0.10$:
   $$
\mu_{\text{Sepsis}} \ge 0.70 - \nu_{C_{\text{sep}}} \ge 0.70 - 0.05 = 0.65,
$$
   $$
\nu_{\text{Sepsis}} \le 1.10 - \mu_{C_{\text{sep}}} \le 1.10 - 0.46 = 0.64.
$$
3. *Negative IF-GCI $\langle \text{NegativeBloodCulture} \sqsubseteq \neg\text{Sepsis}, (0.85, 0.05) \rangle$:*
   Since $\neg\text{Sepsis}$ evaluates to $(\nu_{\text{Sepsis}}, \mu_{\text{Sepsis}})$ and $\text{NegativeBloodCulture}(\text{pat\_01}) \succeq (0.10, 0.80)$ gives $\mu_{\text{NBC}} \ge 0.10$ and $\nu_{\text{NBC}} \le 0.80$:
   $$
\nu_{\text{NBC}} + \nu_{\text{Sepsis}} \ge 0.85 \implies \nu_{\text{Sepsis}} \ge 0.85 - 0.80 = 0.05,
$$
   $$
\mu_{\text{NBC}} + \mu_{\text{Sepsis}} - 1 \le 0.05 \implies \mu_{\text{Sepsis}} \le 1.05 - 0.10 = 0.95.
$$
4. *Combining with the $L^*$ invariant $\mu_{\text{Sepsis}} + \nu_{\text{Sepsis}} \le 1$:*
   - Since $\mu_{\text{Sepsis}} \ge 0.65$, we must have $\nu_{\text{Sepsis}} \le 1 - 0.65 = 0.35$ (tighter than $0.64$). Hence the feasible region is $\mu_{\text{Sepsis}} \in [0.65, 0.95]$ and $\nu_{\text{Sepsis}} \in [0.05, 0.35]$.
   - Taking the infimum/supremum over all models $\mathcal{I} \models \mathcal{K}_{\text{clin}}$ (Definition 6.2):
     $$
\text{glb}(\mathcal{K}_{\text{clin}}, \text{Sepsis}(\text{pat\_01})) = (0.65, 0.35), \qquad \text{lub}(\mathcal{K}_{\text{clin}}, \text{Sepsis}(\text{pat\_01})) = (0.95, 0.05).
$$
   Notice that while $(0.65, 0.35)$ has $\pi = 0$, the **epistemic interval** between $\text{glb}$ and $\text{lub}$ spans $\mu \in [0.65, 0.95]$ (a $0.30$ indeterminacy gap caused by the pending blood culture). If the clinician updates $\langle \text{NegativeBloodCulture}(\text{pat\_01}) \succeq (0.00, 0.95) \rangle$ (culture positive for bacteria, ruling out negative culture), then $\mu_{\text{Sepsis}}$ is no longer capped below $1$; conversely, if the culture comes back strongly negative $\langle \text{NegativeBloodCulture}(\text{pat\_01}) \succeq (0.90, 0.05) \rangle$, then $\mu_{\text{Sepsis}} \le 1.05 - 0.90 = 0.15$, which **clashes** with $\mu_{\text{Sepsis}} \ge 0.65$—making the KB inconsistent and alerting the clinician to a contradiction between the clinical criteria and the microbiology result (prompting belief revision and antibiotic de-escalation).

**Step 3: Differential Diagnosis 2 — `BacterialPneumonia(pat_01)`.**
1. *Antecedent conjunction $C_{\text{bp}}$:*
   $$
T^*_{L}\bigl((0.90, 0.00), (0.80, 0.00)\bigr) = (0.70, 0.00),
$$
   $$
T^*_{L}\bigl((0.70, 0.00), (0.85, 0.05)\bigr) = (0.55, 0.05).
$$
2. *Positive IF-GCI $\langle C_{\text{bp}} \sqsubseteq \text{BacterialPneumonia}, (0.90, 0.05) \rangle$:*
   $$
\mu_{\text{BP}} \ge 0.90 - 0.05 = 0.85, \qquad \nu_{\text{BP}} \le 1.05 - 0.55 = 0.50.
$$
3. *Negative IF-GCI $\langle \text{PositiveViralPCR} \sqsubseteq \neg\text{BacterialPneumonia}, (0.80, 0.10) \rangle$:*
   With $\mu_{\text{PCR}} \ge 0.05$ and $\nu_{\text{PCR}} \le 0.85$:
   $$
\nu_{\text{BP}} \ge 0.80 - 0.85 = 0 \text{ (i.e., } \nu_{\text{BP}} \ge 0.00\text{)}, \qquad \mu_{\text{BP}} \le \min(1,\, 1.10 - 0.05) = 1.00.
$$
4. *Applying $\mu_{\text{BP}} + \nu_{\text{BP}} \le 1$:* Since $\mu_{\text{BP}} \ge 0.85$, $\nu_{\text{BP}} \le 1 - 0.85 = 0.15$. Thus:
   $$
\text{glb}(\mathcal{K}_{\text{clin}}, \text{BacterialPneumonia}(\text{pat\_01})) = (0.85, 0.15), \qquad \text{lub}(\mathcal{K}_{\text{clin}}, \text{BacterialPneumonia}(\text{pat\_01})) = (1.00, 0.00).
$$

**Step 4: Differential Diagnosis 3 — `ViralPneumonia(pat_01)`.**
1. *Antecedent conjunction $C_{\text{vp}}$:*
   Since $\exists \text{hasImaging}.\text{BilateralGGO} \le_{L^*} (0.20, 0.65)$ (and no positive lower bound is asserted for `BilateralGGO` beyond $(0, 1)$), $\mu_{C_{\text{vp}}}$ can be $0$ and $\nu_{C_{\text{vp}}}$ can be $0.65$ (or up to $1$). Thus the positive rule yields no non-trivial lower bound on $\mu_{\text{VP}}$ ($\mu_{\text{VP}} \ge 0.00$).
2. *Negative IF-GCI $\langle \exists \text{hasCRP}.\text{HighCRP} \sqsubseteq \neg\text{ViralPneumonia}, (0.75, 0.10) \rangle$:*
   With $\exists \text{hasCRP}.\text{HighCRP} = (0.80, 0.00)$:
   $$
\nu_{\text{VP}} \ge 0.75 - 0.00 = 0.75, \qquad \mu_{\text{VP}} \le 1.10 - 0.80 = 0.30.
$$
   Since $\nu_{\text{VP}} \ge 0.75$, the $L^*$ constraint $\mu_{\text{VP}} + \nu_{\text{VP}} \le 1$ tightens the upper bound on $\mu_{\text{VP}}$ to $1 - 0.75 = 0.25$!
   Thus:
   $$
\text{glb}(\mathcal{K}_{\text{clin}}, \text{ViralPneumonia}(\text{pat\_01})) = (0.00, 1.00), \qquad \text{lub}(\mathcal{K}_{\text{clin}}, \text{ViralPneumonia}(\text{pat\_01})) = (0.25, 0.75).
$$

### 9.1.4 Clinical Decision Matrix via Score and Accuracy

| Diagnosis | $\text{glb}(\mathcal{K}_{\text{clin}}, C(\text{pat\_01}))$ | $\text{lub}(\mathcal{K}_{\text{clin}}, C(\text{pat\_01}))$ | Worst-Case Score $S(\text{glb})$ | Best-Case Score $S(\text{lub})$ | $\mu$-Uncertainty ($\mu_{\text{lub}} - \mu_{\text{glb}}$) | Clinical Action |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `BacterialPneumonia` | $(0.85, 0.15)$ | $(1.00, 0.00)$ | $+0.70$ | $+1.00$ | $0.15$ | **Immediate Intervention** (empiric IV antibiotics) |
| `Sepsis` | $(0.65, 0.35)$ | $(0.95, 0.05)$ | $+0.30$ | $+0.90$ | $0.30$ | **Sepsis Bundle + Order Blood Culture** (high uncertainty gap) |
| `ViralPneumonia` | $(0.00, 1.00)$ | $(0.25, 0.75)$ | $-1.00$ | $-0.50$ | $0.25$ | **Deprioritize** (ruled out by high CRP & absent GGO) |

Because `BacterialPneumonia` has a high worst-case Score $S(\text{glb}) = +0.70$ and `Sepsis` has $S(\text{glb}) = +0.30$ with a $0.30$ indeterminacy gap between $\text{glb}$ and $\text{lub}$, the triage engine recommends **immediate empirical antibiotics and sepsis bundle initiation**, paired with **urgent blood culture** to collapse the epistemic uncertainty on `Sepsis`.

---

## 9.2 Case Study 2: Autonomous Vehicle Sensor Fusion and Scene Safety

Autonomous vehicles operating in adverse weather must fuse heterogeneous sensors—**LiDAR**, **RGB Camera**, and **77 GHz Radar**—whose reliability degrades asymmetrically in rain, fog, or glare. A single scalar confidence in $[0, 1]$ cannot distinguish between *strong negative evidence* (a LiDAR raycast passing cleanly through empty space) and *sensor occlusion* (heavy rain attenuating both LiDAR and Camera returns). Using $L^*$, we map:
- $\mu$: positive object detection confidence,
- $\nu$: free-space / negative detection evidence,
- $\pi = 1 - \mu - \nu$: atmospheric attenuation, occlusion, or inter-sensor disagreement.

### 9.2.1 Sensor-Fusion Ontology in $\mathcal{IF}$-$\mathcal{SHIN}$

We formulate the scene-safety knowledge base $\mathcal{K}_{\text{av}} = (\mathcal{T}_{\text{av}}, \mathcal{A}_{\text{av}})$ in $\mathcal{IF}$-$\mathcal{SHIN}$ using **Zadeh conjunction** $T^*_Z\bigl((\mu_1,\nu_1), (\mu_2,\nu_2)\bigr) = (\min(\mu_1,\mu_2), \max(\nu_1,\nu_2))$ for non-compensatory sensor agreement, combined with **Łukasiewicz implication** $I^*_{L}$ for graded safety rules.

Let us define the IF-TBox $\mathcal{T}_{\text{av}}$:
1. **Sensor-Modality Subsumptions:**
   $$
\langle \exists \text{detectedBy}.(\text{RadarSensor} \sqcap \text{RainReliable}) \sqsubseteq \text{RadarConfirmedTarget},\; (1, 0) \rangle
$$
   $$
\langle (\ge 2\;\text{detectedBy}.\text{ActiveSensor}) \sqsubseteq \text{MultiModalTarget},\; (1, 0) \rangle
$$
2. **Crosswalk Pedestrian & Safety Actions:**
   $$
\langle \text{RadarConfirmedTarget} \sqcap \text{MultiModalTarget} \sqcap \exists \text{locatedIn}.\text{CrosswalkZone} \sqsubseteq \text{PedestrianInCrosswalk},\; (0.85, 0.05) \rangle
$$
   $$
\langle \text{FreeSpaceConfirmed} \sqsubseteq \neg\text{PedestrianInCrosswalk},\; (0.80, 0.10) \rangle
$$
   $$
\langle \text{PedestrianInCrosswalk} \sqsubseteq \text{EmergencyBrakeRequired},\; (0.90, 0.05) \rangle
$$
3. **Occlusion Caution Rule:**
   $$
\langle \exists \text{locatedIn}.\text{CrosswalkZone} \sqcap \neg\text{FreeSpaceConfirmed} \sqsubseteq \text{SpeedReductionRequired},\; (0.85, 0.05) \rangle
$$

```mermaid
flowchart LR
    L["LiDAR (Backscatter)<br/>(0.45, 0.15) π=0.40"] --> DB["detectedBy"]
    C["Camera (Glare)<br/>(0.35, 0.25) π=0.40"] --> DB
    R["77GHz Radar (Rain-Resilient)<br/>(0.82, 0.05) π=0.13"] --> DB
    DB --> MM["MultiModalTarget<br/>(>= 2 detectedBy.ActiveSensor)<br/>(0.45, 0.15)"]
    DB --> RC["RadarConfirmedTarget<br/>(0.82, 0.05)"]
    CW["locatedIn.CrosswalkZone<br/>(0.88, 0.04)"] --> PIC["PedestrianInCrosswalk<br/>glb: (0.70, 0.30)"]
    MM --> PIC
    RC --> PIC
    FS["FreeSpaceConfirmed<br/>(0.15, 0.75)"] -.->|"¬PedestrianInCrosswalk"| PIC
    PIC --> AEB["EmergencyBrakeRequired<br/>glb: (0.60, 0.35)"]
```

### 9.2.2 Worked Numerical Trace: Urban Intersection in Heavy Rain

At timestamp $t_0$, the ego vehicle approaches crosswalk `cw_01` in heavy rain. Object `obj_17` is tracked by three active sensors (`lidar_1`, `cam_1`, `radar_1`). The perception front-end populates $\mathcal{A}_{\text{av}}$:
- $\langle \text{ActiveSensor}(\text{lidar\_1}) \succeq (1, 0) \rangle$, $\quad \langle \text{detectedBy}(\text{obj\_17}, \text{lidar\_1}) \succeq (0.45, 0.15) \rangle$ ($\pi = 0.40$, rain backscatter).
- $\langle \text{ActiveSensor}(\text{cam\_1}) \succeq (1, 0) \rangle$, $\quad \langle \text{detectedBy}(\text{obj\_17}, \text{cam\_1}) \succeq (0.35, 0.25) \rangle$ ($\pi = 0.40$, headlight glare).
- $\langle \text{ActiveSensor}(\text{radar\_1}) \succeq (1, 0) \rangle$, $\quad \langle \text{RainReliable}(\text{radar\_1}) \succeq (0.95, 0.00) \rangle$, $\quad \langle \text{detectedBy}(\text{obj\_17}, \text{radar\_1}) \succeq (0.82, 0.05) \rangle$ ($\pi = 0.13$).
- $\langle \text{locatedIn}(\text{obj\_17}, \text{cw\_01}) \succeq (0.90, 0.04) \rangle$, $\quad \langle \text{CrosswalkZone}(\text{cw\_01}) \succeq (0.88, 0.04) \rangle$.
- $\langle \text{FreeSpaceConfirmed}(\text{obj\_17}) \succeq (0.15, 0.75) \rangle$ (radar detects a strong return; LiDAR fails to confirm free space, so $\nu_{\text{FSC}} \le 0.75$ and $\mu_{\text{FSC}} \ge 0.15$).

**Step 1: Evaluate Sensor-Fusion Concepts.**
- `RadarConfirmedTarget(obj_17)`:
  $$
T^*_Z\bigl((0.82, 0.05),\, T^*_Z((1, 0), (0.95, 0.00))\bigr) = (0.82, 0.05).
$$
- `MultiModalTarget(obj_17)` ($\ge 2\;\text{detectedBy}.\text{ActiveSensor}$):
  Ranking the three sensor pairs $(0.82, 0.05)$, $(0.45, 0.15)$, and $(0.35, 0.25)$, the $2$-nd strongest detection gives:
  $$
\text{MultiModalTarget}^{\mathcal{I}}(\text{obj\_17}) \ge_{L^*} (0.45, 0.15).
$$
- `locatedIn.CrosswalkZone`:
  $$
T^*_Z\bigl((0.90, 0.04), (0.88, 0.04)\bigr) = (0.88, 0.04).
$$
- Conjunction of the three antecedents under $T^*_Z$:
  $$
C_{\text{av}}^{\mathcal{I}}(\text{obj\_17}) \ge_{L^*} \bigl(\min(0.82, 0.45, 0.88),\; \max(0.05, 0.15, 0.04)\bigr) = (0.45, 0.15).
$$

**Step 2: Derive BIFB for `PedestrianInCrosswalk(obj_17)`.**
- From $\langle C_{\text{av}} \sqsubseteq \text{PedestrianInCrosswalk}, (0.85, 0.05) \rangle$ under $I^*_{L}$:
  $$
\mu_{\text{PIC}} \ge 0.85 - \nu_{C_{\text{av}}} \ge 0.85 - 0.15 = 0.70, \qquad \nu_{\text{PIC}} \le 1.05 - 0.45 = 0.60.
$$
- From $\langle \text{FreeSpaceConfirmed} \sqsubseteq \neg\text{PedestrianInCrosswalk}, (0.80, 0.10) \rangle$ with $\mu_{\text{FSC}} \ge 0.15$ and $\nu_{\text{FSC}} \le 0.75$:
  $$
\nu_{\text{PIC}} \ge 0.80 - 0.75 = 0.05, \qquad \mu_{\text{PIC}} \le 1.10 - 0.15 = 0.95.
$$
- Enforcing $\mu_{\text{PIC}} + \nu_{\text{PIC}} \le 1$ caps $\nu_{\text{PIC}} \le 1 - 0.70 = 0.30$:
  $$
\text{glb}(\mathcal{K}_{\text{av}}, \text{PedestrianInCrosswalk}(\text{obj\_17})) = (0.70, 0.30), \qquad \text{lub}(\mathcal{K}_{\text{av}}, \text{PedestrianInCrosswalk}(\text{obj\_17})) = (0.95, 0.05).
$$

**Step 3: Propagate to `EmergencyBrakeRequired(obj_17)`.**
Applying $\langle \text{PedestrianInCrosswalk} \sqsubseteq \text{EmergencyBrakeRequired}, (0.90, 0.05) \rangle$ with $\mu_{\text{PIC}} \ge 0.70$ and $\nu_{\text{PIC}} \le 0.30$:
$$
\mu_{\text{AEB}} \ge 0.90 - 0.30 = 0.60, \qquad \nu_{\text{AEB}} \le 1.05 - 0.70 = 0.35.
$$
With no upper-bound constraints on `EmergencyBrakeRequired`, $\mu_{\text{AEB}} \in [0.60, 1.00]$ and $\nu_{\text{AEB}} \in [0.00, 0.35]$ (since $\nu_{\text{AEB}} \le 0.35$ already satisfies $\mu_{\text{AEB}} + \nu_{\text{AEB}} \le 1$ at $\mu_{\text{AEB}} = 0.60$):
$$
\text{glb}(\mathcal{K}_{\text{av}}, \text{EmergencyBrakeRequired}(\text{obj\_17})) = (0.60, 0.35), \qquad S(\text{glb}) = +0.25 > 0.
$$
Notice the crucial safety insight: even though LiDAR ($0.45$) and Camera ($0.35$) are individually below a typical $0.50$ crisp threshold due to heavy rain, their *negative* evidence is low ($\nu \le 0.25$) and Radar confirms the target, so IFDL triggers **Autonomous Emergency Braking** ($S(\text{glb}) = +0.25 > 0$) rather than ignoring an occluded pedestrian.

---

## 9.3 Case Study 3: Trust-Aware E-Commerce Recommender Systems

Modern e-commerce platforms face two coupled challenges: **sparse or bot-manipulated product reviews** and **transitive social trust**. Suppose user `u_alice` is shopping for wireless headphones among three candidates (`prod_A`, `prod_B`, `prod_C`). Standard collaborative filtering averages star ratings, which cannot distinguish a product with 60 verified positive reviews and 40 unverified/suspicious reviews from a product with 60 verified positive and 40 verified negative reviews.

In $\mathcal{IF}$-$\mathcal{SHIN}$, we represent review quality for product $p$ as an $L^*$ pair $(\mu, \nu)$:
- $\mu$: fraction of **verified, authentic positive** reviews,
- $\nu$: fraction of **verified, authentic negative** reviews,
- $\pi = 1 - \mu - \nu$: **unverified, sparse, or bot-suspected** reviews.

### 9.3.1 Trust and Quality Ontology

Let $\mathcal{K}_{\text{rec}} = (\mathcal{T}_{\text{rec}}, \mathcal{R}_{\text{rec}}, \mathcal{A}_{\text{rec}})$ use Łukasiewicz IF logic $(T^*_{L}, S^*_{L}, N^*_s, I^*_{L})$.
- **RBox $\mathcal{R}_{\text{rec}}$:** $\text{Trans}(\text{trusts})$ (social trust propagates transitively, decaying via $T^*_{L}$).
- **TBox $\mathcal{T}_{\text{rec}}$:**
  1. A product is `WellReviewed` if it has at least 3 verified positive reviews of `HighQuality`:
     $$
\langle (\ge 3\;\text{hasVerifiedReview}.\text{HighQuality}) \sqsubseteq \text{WellReviewed},\; (0.90, 0.05) \rangle
$$
  2. A product receives a `TrustedEndorsement` if reviewed by someone `u_alice` trusts (directly or transitively):
     $$
\langle \exists \text{reviewedBy}.\bigl(\text{TrustedByAlice} \sqcap \text{VerifiedBuyer}\bigr) \sqsubseteq \text{TrustedEndorsement},\; (0.95, 0.05) \rangle
$$
  3. Final recommendation concept:
     $$
\langle \text{WellReviewed} \sqcap \text{TrustedEndorsement} \sqsubseteq \text{RecommendedForAlice},\; (0.95, 0.05) \rangle
$$

```mermaid
flowchart TD
    UA["u_alice"] -->|"trusts (0.85, 0.05)"| UB["u_bob"]
    UB -->|"trusts (0.80, 0.10)"| UC["u_carol"]
    UA -.->|"Transitive Closure (T*_L)<br/>(0.65, 0.15)"| UC
    REV["Product Reviews<br/>μ: Verified Pos | ν: Verified Neg<br/>π: Unverified / Bot-Suspected"] --> RSN["IF-SHIN Reasoner<br/>(>=3 hasVerifiedReview.HighQuality)"]
    UC --> RSN
    RSN --> RANK["Lexicographic Ranker (S, H)<br/>1. prod_B: S=0.60, H=0.90<br/>2. prod_C: S=0.60, H=0.60<br/>3. prod_A: S=0.34, H=0.50"]
```

### 9.3.2 Transitive Trust Propagation and Product Ranking

Suppose `u_alice` trusts `u_bob` at $(0.85, 0.05)$ and `u_bob` trusts `u_carol` at $(0.80, 0.10)$. By $\text{Trans}(\text{trusts})$ under $T^*_{L}$:
$$
\text{trusts}^{\mathcal{I}}(\text{u\_alice}, \text{u\_carol}) \ge_{L^*} T^*_{L}\bigl((0.85, 0.05), (0.80, 0.10)\bigr) = (0.65, 0.15).
$$
Thus `TrustedByAlice(u_carol)` $\succeq (0.65, 0.15)$, while `TrustedByAlice(u_bob)` $\succeq (0.85, 0.05)$.

Now compare the three candidate products based on their aggregated verified review profiles $(\mu, \nu)$ and trusted-reviewer endorsements:

1. **`prod_A`:** 420 verified positive, 80 verified negative, 500 unverified/bot-flagged reviews $\implies$ `WellReviewed(prod_A)` $= (0.42, 0.08)$ ($\pi = 0.50$). Reviewed by `u_carol` with `HighQuality` $= (0.70, 0.10)$, giving `TrustedEndorsement` $\succeq (0.35, 0.25)$.
   - Score: $S(0.42, 0.08) = 0.42 - 0.08 = +0.34$; Accuracy: $H(0.42, 0.08) = 0.50$.

2. **`prod_B`:** 750 verified positive, 150 verified negative, 100 unverified reviews $\implies$ `WellReviewed(prod_B)` $= (0.75, 0.15)$ ($\pi = 0.10$). Reviewed by `u_bob` with `HighQuality` $= (0.90, 0.05)$, giving `TrustedEndorsement` $\succeq (0.75, 0.10)$.
   - Under $T^*_{L}$: $\text{WellReviewed} \sqcap \text{TrustedEndorsement} = (0.50, 0.25)$, and $\text{RecommendedForAlice}(\text{prod\_B}) \succeq (0.70, 0.30)$ (since $I^*_{L}$ gives $\mu \ge 0.70$ and $\nu \le 0.55$, tightened to $\nu \le 1 - 0.70 = 0.30$ by $\mu + \nu \le 1$; or by direct review quality $(0.75, 0.15)$: $S = 0.75 - 0.15 = +0.60$, $H = 0.75 + 0.15 = 0.90$).

3. **`prod_C`:** 600 verified positive, 0 verified negative, 400 unverified/sparse reviews $\implies$ `WellReviewed(prod_C)` $= (0.60, 0.00)$ ($\pi = 0.40$).
   - Score: $S(0.60, 0.00) = 0.60 - 0.00 = +0.60$; Accuracy: $H(0.60, 0.00) = 0.60$.

Applying the lexicographic total order $(S, H)$ from Proposition 1.2:
- `prod_B` and `prod_C` tie on Score ($S = +0.60$), outperforming `prod_A` ($S = +0.34$).
- To break the tie between `prod_B` and `prod_C`, the Accuracy function compares $H(\text{prod\_B}) = 0.90 > 0.60 = H(\text{prod\_C})$ (equivalently, $\pi_{\text{B}} = 0.10 < 0.40 = \pi_{\text{C}}$).
- Final ranking: **`prod_B` $\succ$ `prod_C` $\succ$ `prod_A`**.

In a standard fuzzy recommender, `prod_B` and `prod_C` would be indistinguishable (or `prod_C` with zero negative reviews might be naively preferred). IFDL penalizes `prod_C`'s $40\%$ unverified review margin, ranking the well-verified `prod_B` first.

---

## 9.4 Engineering Blueprint: Encoding and Reasoning with IFDL Ontologies

Deploying IFDL in production requires (1) a standards-compatible serialization format, (2) a solver pipeline connecting tableau expansion to MILP optimization, and (3) principled fragment selection to balance expressivity against runtime complexity.

### 9.4.1 Serializing IFDL in OWL 2 / Turtle Annotations

Following the **FuzzyOWL2** annotation convention, IFDL axioms are encoded as standard OWL 2 axioms annotated with `ifdl:truthValue` (for $L^*$ pairs), `ifdl:datatype` (for IF concrete predicates), and `ifdl:modifier` (for linguistic hedges). Standard OWL 2 parsers can read the ontology without breaking schema compatibility, while an IFDL-aware pre-processor extracts the $L^*$ annotations:

```turtle
@prefix owl:  <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd:  <http://www.w3.org/2001/XMLSchema#> .
@prefix ifdl: <http://example.org/ifdl#> .
@prefix clin: <http://example.org/clinical#> .

# 1. IF-GCI Annotation: <BacterialPneumonia_Antecedent \sqsubseteq BacterialPneumonia, (0.90, 0.05)>
clin:BacterialPneumonia_Criteria rdfs:subClassOf clin:BacterialPneumonia .
[] a owl:Axiom ;
   owl:annotatedSource   clin:BacterialPneumonia_Criteria ;
   owl:annotatedProperty rdfs:subClassOf ;
   owl:annotatedTarget   clin:BacterialPneumonia ;
   ifdl:mu "0.90"^^xsd:decimal ;
   ifdl:nu "0.05"^^xsd:decimal .

# 2. IF-ABox Assertion: <LobarConsolidation(img_xray) >= (0.90, 0.05)>
clin:img_xray a clin:LobarConsolidation .
[] a owl:Axiom ;
   owl:annotatedSource   clin:img_xray ;
   owl:annotatedProperty rdf:type ;
   owl:annotatedTarget   clin:LobarConsolidation ;
   ifdl:boundType "geq" ;
   ifdl:mu "0.90"^^xsd:decimal ;
   ifdl:nu "0.05"^^xsd:decimal .
```

### 9.4.2 Tableau + MILP Solver Pipeline

As established in Chapters 6 and 7, an expressive IFDL reasoner (for $\mathcal{IF}$-$\mathcal{ALC}$ through $\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$) executes a four-stage pipeline:
1. **Absorption & Normalization (Ch. 7):** Absorb simple GCIs into lazy unfolding rules to avoid exponential branching on every domain individual.
2. **Tableau Expansion (Ch. 6):** Expand ABox assertions into a clash-free completion forest $\mathcal{F}$ with symbolic $L^*$-variables $\mu_{C,x}, \nu_{C,x} \in [0, 1]$ and $L^*$-invariants $\mu_{C,x} + \nu_{C,x} \le 1$.
3. **MILP Translation (Ch. 6):** Compile all symbolic constraints (Łukasiewicz inequalities and binary indicator variables for Zadeh $\min/\max$ branches) into a Mixed-Integer Linear Program.
4. **Single-Pass BIFB Optimization:** Solve four linear objectives (or two per bound) using an off-the-shelf MILP solver such as **HiGHS**, **Gurobi**, or **PuLP**:

```python
import pulp

def compute_sepsis_bifb():
    prob = pulp.LpProblem("Sepsis_BIFB", pulp.LpMinimize)
    mu_s = pulp.LpVariable("mu_Sepsis", lowBound=0, upBound=1)
    nu_s = pulp.LpVariable("nu_Sepsis", lowBound=0, upBound=1)

    # L* lattice constraint
    prob += mu_s + nu_s <= 1.0
    # Positive IF-GCI (after antecedent evaluation: mu_C >= 0.46, nu_C <= 0.05)
    prob += mu_s >= 0.70 - 0.05
    prob += nu_s <= 1.10 - 0.46
    # Negative IF-GCI (pending blood culture: mu_NBC >= 0.10, nu_NBC <= 0.80)
    prob += nu_s >= 0.85 - 0.80
    prob += mu_s <= 1.05 - 0.10

    # Solve glb = (min mu_s, max nu_s)
    prob.setObjective(mu_s)
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    mu_glb = pulp.value(mu_s)

    prob.sense = pulp.LpMaximize
    prob.setObjective(nu_s)
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    nu_glb = pulp.value(nu_s)
    return (round(mu_glb, 4), round(nu_glb, 4))  # Returns (0.65, 0.35)
```

### 9.4.3 Choosing the Right IFDL Fragment

Selecting the right fragment from Chapters 4–8 depends on whether the bottleneck is **TBox expressivity** (disjunction, negation, qualified number restrictions) or **ABox data scale** (millions of individuals or relational database rows):

| Fragment | Expressive Features | Data / Combined Complexity | Reasoning Engine | Ideal Use Case |
| :--- | :--- | :--- | :--- | :--- |
| **$\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$** | Negation, $\forall$, $\ge n$, $\text{Trans}$, $\cdot^-$, concrete domains, hedges | $\text{ExpTime}$-complete | Tableau + MILP (HiGHS / Gurobi) | Clinical triage, AV sensor-fusion rules, regulatory compliance |
| **$\mathcal{IF}$-$\mathcal{ALC}$** | Full Boolean concepts, $\exists, \forall$ | $\text{PSpace}$-complete (unfoldable) / $\text{ExpTime}$ | Tableau + MILP | Medium-sized domain ontologies without role hierarchies |
| **$\mathcal{IF}$-$\mathcal{EL}^{++}$** | $\sqcap, \exists$, concrete domains (no $\neg$, $\forall$, $\sqcup$) | **$\text{PTime}$** | Polynomial completion rules | Large biomedical taxonomies (SNOMED-CT scale) |
| **$\mathcal{IF}$-$\text{DL-Lite}$** | Lightweight hierarchies, domain/range, disjointness | **$\text{AC}^0$** (data complexity) | OBDA / SQL query rewriting | Massive e-commerce review logs & enterprise data warehouses |
| **$\mathcal{IF}$-RL / $\mathcal{IF}$-Horn-$\mathcal{ALC}$** | Horn rules, $\sqcap$, $\exists$ in body, $\forall$ / $\le 1$ in head, role chains | **$\text{PTime}$** (data complexity) | Forward-chaining materialization via $\mathcal{IF}$-Datalog / Semi-Naive $T_{\mathcal{P}}$ fixpoint | Read-heavy knowledge graphs and real-time threat/alert propagation |

---

## Chapter Summary

- **Clinical Triage ($\mathcal{IF}$-$\mathcal{SHIN}(\mathbf{D})$):** Separating counter-evidence $\nu$ from hesitation $\pi$ allows pending lab tests to widen the $(\text{glb}, \text{lub})$ interval without suppressing urgent intervention when lower bounds on `BacterialPneumonia` or `Sepsis` are already high.
- **Autonomous Perception ($\mathcal{IF}$-$\mathcal{SHIN}$):** Modeling LiDAR, Camera, and Radar detections in $L^*$ prevents false negatives in heavy rain by distinguishing rain-induced hesitation ($\pi$) from confirmed free space ($\nu$).
- **Trust-Aware Recommendation:** Transitive trust propagation combined with $(\mu, \nu, \pi)$ review modeling enables the lexicographic $(S, H)$ order to break ties in favor of products with lower unverified/bot-suspected hesitation.
- **Engineering Deployment:** IFDL ontologies serialize cleanly via OWL 2 / Turtle annotations, compile to MILP for exact BIFB computation, and scale to web-scale data via $\mathcal{IF}$-$\mathcal{EL}^{++}$, $\mathcal{IF}$-$\text{DL-Lite}$ OBDA, or $\mathcal{IF}$-RL forward-chaining materialization.

---

## Capstone Exercises

1. **Clinical Triage Update (Confirmatory Test Collapse):**  
   In Case Study 1 (Section 9.1), suppose the blood culture returns **positive** for *Streptococcus pneumoniae*, updating $\mathcal{A}_{\text{clin}}$ with $\langle \text{NegativeBloodCulture}(\text{pat\_01}) \succeq (0.00, 0.95) \rangle$. Recompute $\text{glb}(\mathcal{K}_{\text{clin}}, \text{Sepsis}(\text{pat\_01}))$ and $\text{lub}(\mathcal{K}_{\text{clin}}, \text{Sepsis}(\text{pat\_01}))$, and verify how the Score $S$ and $\mu$-uncertainty change.

2. **Autonomous Vehicle Clear-Weather Counterfactual:**  
   In Case Study 2 (Section 9.2), suppose the weather clears and LiDAR + Camera confirm free space: $\text{detectedBy}(\text{obj\_17}, \text{lidar\_1}) = (0.05, 0.90)$, $\text{detectedBy}(\text{obj\_17}, \text{cam\_1}) = (0.05, 0.85)$, and $\text{FreeSpaceConfirmed}(\text{obj\_17}) \succeq (0.90, 0.05)$. Recompute `MultiModalTarget` and `PedestrianInCrosswalk`, and explain whether `EmergencyBrakeRequired` triggers or a clash occurs.

3. **Recommender System Bot-Attack Simulation:**  
   In Case Study 3 (Section 9.3), suppose a botnet floods `prod_A` with 1,000 unverified 5-star reviews, shifting its verified profile from $(0.42, 0.08)$ to $(0.21, 0.04)$ ($\pi = 0.75$). Compute the new Score $S$ and Accuracy $H$ for `prod_A`, and contrast this with how a naive crisp average rating would behave.

4. **MILP Encoding for Zadeh vs. Łukasiewicz:**  
   Extend the Python/PuLP snippet in Section 9.4.2 to add a binary indicator variable $z \in \{0, 1\}$ that enforces a Zadeh conjunction $\mu_{\text{conj}} = \min(\mu_1, \mu_2)$ using Big-$M$ linear constraints.

5. **Fragment Selection Architecture:**  
   A hospital network wants to deploy an IFDL system across 250,000 clinical concepts (SNOMED-CT) and 10 million patient EHR rows stored in PostgreSQL. Which fragment(s) from Section 9.4.3 should they choose for (a) taxonomy classification and (b) real-time patient cohort querying, and why?

---

[← Previous: Chapter 8](./chapter-08-forward-chaining-reasoning.md) | [Table of Contents](./README.md) | [Next: Appendix A →](./appendix-a-notation-and-solutions.md)
