# Math/Logic Oversight Review

## 1. Chapter 3 — Epistemic indistinguishability theorem is overgeneralized

**Location:** `chapter-03-fuzzy-description-logics.md`, §3.5, Theorem 3.1, lines 210–216

**Severity:** High

The theorem says that any symmetry-preserving scalar mapping must assign both complete ignorance and symmetric conflict to `0.5`, and that the `[0,1]` representation can therefore never distinguish them.

This is not true for every scalar mapping. Under the specific maximum-entropy/midpoint convention described in the chapter, both states can be assigned `0.5`, but alternative encodings can separate them by assigning different scalars to ignorance and conflict.

**Recommended correction:** Qualify the claim: ordinary `[0,1]` fuzzy DLs do not retain independent positive, negative, and hesitation components, but they can distinguish the states if the encoding convention assigns distinct scalar values. Recast the theorem as a statement about the stated midpoint encoding rather than a structural impossibility for every scalar encoding.

## 2. Chapter 6 — BIFB component decomposition is not valid in general

**Location:** `chapter-06-reasoning-tasks-and-tableau-algorithms.md`, §6.2–§6.3, lines 57–96

**Severity:** Severe

The definition splits degree bounds through assertions of the form `(μ, 0)` and `(0, ν)`. These component assertions can impose stronger or different constraints than the corresponding intuitionistic fuzzy pair and are not a valid general decomposition. For example, entailing `C(a) ≥ (0.7, 0.1)` does not entail `C(a) ≥ (0.7, 0)`.

**Recommended correction:** Define and compute BIFB directly over models:

- `glb(K, C(a)) = (inf μ_C(a), sup ν_C(a))`
- `lub(K, C(a)) = (sup μ_C(a), inf ν_C(a))`

Use direct consistency checks for counterexamples:

- `K ∪ {μ_C(a) < μ}`
- `K ∪ {ν_C(a) > ν}`

for lower bounds, and the dual checks for upper bounds.

## 3. Chapter 6 — Universal tableau rule does not enforce the successor meet

**Location:** `chapter-06-reasoning-tasks-and-tableau-algorithms.md`, §6.4.2, lines 208–211

**Severity:** Severe

The `∀`-rule adds only `x_{∀R.C} ≤ I*(R(u), C(u))` for each successor. It does not require `x_{∀R.C}` to equal the meet of all successor implications. As a result, symbolic values can be left below the actual universal value, producing an unsound accepted upper/lower bound assertion.

**Recommended correction:** Encode the universal value as the meet of all successor implication values:

`x_{∀R.C} = ⨅_u I*(R(u), C(u))`

with the usual fresh-witness or no-successor handling. Apply upper/lower assertions only after this constraint is imposed.

## 4. Chapter 6 — Completeness proof relies on an unsupported witnessed-model assumption

**Location:** `chapter-06-reasoning-tasks-and-tableau-algorithms.md`, §6.5, Theorem 6.1 completeness proof, lines 281–295

**Severity:** Major

The completeness argument assumes that Zadeh and Łukasiewicz semantics always have the witnessed-model property and that every existential/universal supremum or infimum is attained. The chapter neither proves this property nor states it as an explicit assumption. The subsequent blocking/unraveling argument also does not establish that reconstructed values reproduce universal meet constraints.

**Recommended correction:** Either prove and assume the witnessed-model property explicitly or scope the completeness theorem to witnessed models. The proof should additionally show that unraveled copies satisfy the exact `∀` and `∃` values, not merely lower/upper constraints.

## 5. Chapter 5 — `(1, 0)` role-inclusion conclusion is not implication-independent

**Location:** `chapter-05-expressive-ifdl-extensions.md`, §5.1.1 and §5.1.3

**Severity:** Major

The text says that an IF-RIA at `(1, 0)` reduces to `R ≤ S` under a residuated implication. The worked example then states this role inclusion conclusion generally, without identifying the implication semantics used for the deduction. Under other implications, such as Kleene–Dienes, a threshold `(1, 0)` is not necessarily equivalent to componentwise role inclusion.

**Recommended correction:** State the residuated-implication assumption explicitly wherever role inclusion is reduced to `R ≤ S`, or preserve the conclusion as dependent on the selected implication semantics.

## 6. Chapter 9 — Viral pneumonia bounds are inconsistent with the positive and negative rules

**Location:** `chapter-09-real-world-applications-and-case-studies.md`, §9.1.3 and §9.1.4

**Severity:** Severe

The step-by-step derivation for `ViralPneumonia(pat_01)` states `glb = (0.00, 1.00)` even though the supplied positive and negative rules provide nontrivial bounds. In particular:

- The `BilateralGGO` upper bound combined with fever gives a positive lower bound; the chapter currently discards this contribution.
- The negative `HighCRP` rule gives `ν_VP ≥ 0.75`.
- The `L*` invariant tightens the upper membership bound to `μ_VP ≤ 0.25`.

The table and decision matrix therefore do not follow from the derivation and must be recomputed from the complete conjunction and implication constraints.

**Recommended correction:** Recompute `glb/lub` for `ViralPneumonia(pat_01)` directly from the model constraints implied by both IF-GCIs, the `BilateralGGO` upper bound, fever evidence, and `μ + ν ≤ 1`. Update the BIFB diagram, worked trace, decision table, worst/best-case scores, uncertainty value, and clinical action accordingly.

## 7. Appendix A — Incorrect Łukasiewicz implication intermediate formula

**Location:** `appendix-a-notation-and-solutions.md`, §A.2, Chapter 1, Exercise 1.5, line 127

**Severity:** Low

The Łukasiewicz result is shown as:

`(min(1, 1.40, 1.10), max(0, -0.10)) = (1.00, 0.00)`

Those operands are not the operands of the implication definition used in the surrounding text.

**Recommended correction:**

Using

`I*_L((μ1, ν1), (μ2, ν2)) = (min(1, ν1 + μ2), max(0, μ1 + ν2 - 1))`,

compute:

`I*_L((0.40, 0.20), (0.80, 0.10)) = (min(1, 0.20 + 0.80), max(0, 0.40 + 0.10 - 1)) = (1.00, 0.00)`.
