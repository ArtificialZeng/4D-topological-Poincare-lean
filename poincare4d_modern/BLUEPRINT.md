> **Status (2026-12-08): COMPLETE & CLEAN-ROOM VERIFIED (`ROOT READY`).**  
> All architectural layers below have been closed and wired into [`Poincare4DModern/Final/Poincare4DTopological.lean`](Poincare4DModern/Final/Poincare4DTopological.lean) (`SHA-256: 28b2d59035fa66a1...`), passing the independent zero-overlay clean-room kernel gate (`4,608` transitive `.lean` files, `2,287,059` LOC, `151,778` kernel constants, strictly `[propext, Classical.choice, Quot.sound]`, `sorryAx_reached = false`, `EXIT = 0`). See [`../README.md`](../README.md), [`../STATUS.md`](../STATUS.md), and [`coord_lead/W2/CLAUDE_GATE_RESULTS.md`](coord_lead/W2/CLAUDE_GATE_RESULTS.md).

# Modern Lean 4 Blueprint: 4D Topological Poincaré Conjecture

## Frozen Target (`problem.md`)
```lean
theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```
Allowed axioms: `propext`, `Quot.sound`, `Classical.choice` only. Zero `sorry`, zero `admit`.

## Verified Literature Base (`sources/`, read-only)
1. **BKKPR (2021)** — Behrens, Kalmár, Kim, Powell, Ray (eds.), *The Disc Embedding Theorem*, OUP (492 pp.).
2. **FQ (2013)** — Freedman & Quinn, *Topology of 4-Manifolds*, 2013 reformatted edition (290 pp.).
3. **MOR (2023)** — Meier, Orson, Ray, *Null, recursively starlike-equivalent decompositions shrink*, `arXiv:1909.06165` (11 pp.).
4. **PRT (2020)** — Powell, Ray, Teichner, *The 4-dimensional disc embedding theorem and dual spheres*, `arXiv:2006.05209` (18 pp.).

---

## Why This Architecture Replaces the Legacy 2.95M-Line / 46-Leaf R4 Frame

1. **Eliminates Diagram 10.6 and Two-Step Smooth/Topological Handoff**:
   By BKKPR §21.3.1 (p. 302) and FQ §§7.6–7.7 (Thm 7.6, Lemma 7.7.1, Cor 7.7.2, pp. 114–117), the single-end simply-connected smooth proper 5D h-cobordism $W = \text{CappedCylinder } U$ between $P = M \setminus \{p\}$ and $U \cong \mathbb{R}^4$ is handled over $[0, \infty)$ on **one single smooth middle 4-manifold $M_{1/2}$**:
   - All 0/1/4/5-handle trading and controlled $\mathbb{Z}$-basis diagonalization happen **smoothly before any topological Whitney move**.
   - One single invocation of **Controlled Smooth-Input DET** (`FQ Thm 5.8`, specialized to $X = [0, \infty)$, $\pi_1 = 1$) yields pairwise disjoint flat framed embedded Whitney discs simultaneously.
   - Output geometrically dual spheres are **not** needed for h-cobordism cancellation (BKKPR Thm 20.1, p. 288).
2. **Eliminates 1982 $\alpha/\beta$ Ad-Hoc Casson Design Coupling**:
   Replaces Freedman 1982's ad-hoc $\alpha$-shrink with **MOR (2023) Theorem 1.1 / BKKPR Theorem 9.16 & 9.18** (pure metric topology), and pairs it with **BKKPR Chapter 10 (Ball to Ball Theorem = Thm 26.5)** (matching the repo's already-verified Row 9 `AlternatingShrinking` engine).
3. **Eliminates Olean Symlink Unions & Hardcoded Coordinate Structs**:
   Single Lake library `Poincare4DModern` on official Lean 4.35.0; coordinate-free abstractions; strict module size discipline.

---

## Complete 4-Layer Dependency DAG (20 Nodes)

### Layer 0 — Verified Existing Base (100% Closed in `integration` / `stable435`)
- **N01**: `M ≃ₕ S⁴` $\implies$ `P = {p}ᶜ` compact-complement, contractible, second-countable, metrizable, SCI, `P ≃ₚ ℝ⁴` (`ActualProperEquivalence`, `ActualWPackage`).
- **N02**: Smooth structure `IsManifold ∞ P` (`UniverseActualPunctureSmoothing.exists_actual_puncture_smoothing`, Row 3, 100% closed).
- **N03**: Smooth 5D proper h-cobordism `W = CappedCylinder U` with `∂W = P ⊔ U`, `U ≃ₜ ℝ⁴`, and endpoint reduction `Nonempty (W ≃ₜ P × I) → Nonempty (M ≃ₜ S⁴)` (`ActualBareProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product`, Rows 1–3, 100% closed).

### Layer 1 — Decomposition Space Theory & Shrinking (BKKPR Part I + MOR 2023)
- **N04** (`Decomposition/USC.lean`): Decompositions, saturation, USC $\iff$ closed quotient map (BKKPR Prop 4.10), `X/D` compact metrizable (Prop 4.12, Cor 4.13), null compact $\implies$ USC (Lemma 9.3).
- **N05** (`Decomposition/BingShrinking.lean`): Composition of homeomorphism-approximable maps (MOR Prop 2.6) and **Bing Shrinking Criterion rel $X \setminus W$** via Baire Category Theorem (BKKPR Thm 4.1 / 4.18).
- **N06** (`Decomposition/Starlike.lean`): Starlike sets in $\operatorname{Int}(D^n)$, USC radius function approximation by continuous positive functions (BKKPR Prop 9.6), and **Starlike Shrinking Lemma** (BKKPR Lemmas 9.12–9.13 / MOR Lemma 3.1).
- **N07** (`Decomposition/RecursivelyStarlike.lean`): Preservation under locally injective quotients (BKKPR Lemma 9.10 / MOR Lemma 2.9), Starlike-Equivalent Shrinking Lemma (Lemma 9.14 / MOR 3.2), Null Starlike-Equivalent Shrinking (Thm 9.15 / MOR 3.3), **MOR Main Theorem 1.1** (Thm 9.16), and **Starlike Null Theorem on $D^2 \times D^2$** (Thm 9.18 / Thm 26.4 = $\alpha$-shrink).
- **N08** (`Decomposition/BallToBall.lean`): **Ball to Ball Theorem** (BKKPR Thm 10.1 / Thm 26.5 = $\beta$-shrink; bridges to / cleanly re-derives Row 9 `AlternatingShrinking`).
- **N09** (`Decomposition/BingWhitehead.lean`): Shrinking of mixed ramified Bing–Whitehead decompositions of $D^2 \times S^1$ when $\sum b_i / 2^i = \infty$ (BKKPR Thm 8.1, Scholium 8.13 = Thm 26.1, Scholium 26.2).

### Layer 2 — Controlled Smooth-Input Disc Embedding Theorem (BKKPR Parts II & IV + FQ §5.7–5.8)
- **N10** (`Core/DiscEmbeddingInterface.lean`): **SINGLE FROZEN INTERFACE** `ControlledDET` over $X = [0, \infty)$, $\pi_1 = 1$ (FQ Thm 5.8 + BKKPR §11.4), plus compiled non-vacuity witness on $\mathbb{R}^4$.
- **N11** (`Core/SkyscraperAssembly.lean`): Abstract Design-Quotient & Skyscraper Standardness Assembly (BKKPR Ch. 27, Thm 27.1): given a design homeomorphism $\varphi : \mathcal{D} \xrightarrow{\sim} \bar{\mathcal{D}}$, red-blood-cell $\mathcal{H}^+$, null nowhere-dense $\mathcal{G}^+$, and Collar Adding Lemma (BKKPR Lemma 25.1 / 26.11), consumes **N07** ($\alpha$-shrink) and **N08** ($\beta$-shrink) to prove $\widehat{S} \simeq_{t,\text{rel }\partial_-} D^2 \times D^2$.
- **N12**: Smooth 4D generic immersions, intersection pairing $\lambda$, self-intersection $\mu$, finger moves, Whitney discs, tubing, Clifford tori (BKKPR Ch. 11, 15; PRT Thm 1.5).
- **N13**: Immersed discs + dual spheres $\to$ height-4 capped gropes $\to$ 1-storey capped towers (BKKPR Ch. 16–17; simplified by $\pi_1 = 1$, controlled diameter estimates of FQ §5.8).
- **N14**: Tower Building Permit & Skyscraper Embedding Theorem (BKKPR Ch. 18, Prop 18.1, Thm 18.10 = Thm 26.10).
- **N15**: Concrete Skyscraper Design Construction, Red Blood Cells (Lemma 9.11), Collar Adding Lemma (Ch. 25), and Kirby-diagram Bing–Whitehead Link Realization (BKKPR Ch. 13, 14, 24, 25, 28) $\implies$ feeds **N11** + **N09** $\implies$ proves **N10 (`ControlledDET`)**.

### Layer 3 — Proper Smooth 5D Simply-Connected h-Cobordism Theorem (FQ §§7.6–7.7 + BKKPR §20.1)
- **N16** (`Algebra/ControlledUnimodular.lean`): **2-Stride Splitting & Controlled Unimodular Diagonalization over $\mathbb{Z}$**: any spread-1 isomorphism $\partial : \bigoplus_n F_n \xrightarrow{\sim} \bigoplus_n G_n$ of finite-rank free $\mathbb{Z}$-modules splits via $G_{2k} \oplus G_{2k+1} = L_k \oplus R_k$ into pairwise disjoint finite free blocks and reduces to the identity matrix via two parallel rounds of bounded-spread elementary operations (slides + sign flips). Proves controlled $K_1([0,\infty); \mathbb{Z}) = 0$ completely elementarily.
- **N17**: Proper control map $r : W \to [0, \infty)$ making $(W; P, U)$ a $(\delta, 1)$-connected $\delta$-h-cobordism over $[0, \infty)$ (FQ Lemma 7.7.1, 1 end, $\pi_1 = 1$).
- **N18**: Controlled smooth 5D handlebody structure on $(W, P)$ and smooth 0/1/4/5-handle trading to a single smooth 4D middle level $M_{1/2}$ with only 2- and 3-handles (FQ §7.6, BKKPR §20.1).
- **N19**: Applying **N16** via smooth handle slides to reach $\lambda(A_i, B_j) = \delta_{ij}$ with bounded spread, constructing framed duals $\widehat A_i, \widehat B_i$ via finger moves, Whitney discs $\{W_m\}$ in $M_{1/2} \setminus (A \cup B)$, and Clifford-torus duals $\{R_m\}$ (BKKPR Thm 20.1 pp. 285–287; FQ §7.3.1 & §7.6).
- **N20**: Single simultaneous invocation of **N10 (`ControlledDET`)** on $M_{1/2} \setminus \nu(A \cup B)$, disjoint local topological Whitney moves on $D^2 \times D^2$, simultaneous disjoint 2/3-handle cancellation $\implies W \simeq_t P \times [0, 1] \implies$ **N03** $\implies$ `poincare_4d_topological`.
