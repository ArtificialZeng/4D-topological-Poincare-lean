# Source-only declaration snapshots

These are literal source statements, not a successful official-4.35 import of the reference chain. No `sorry`, axiom, or stub was used to load missing declarations. Section variables are copied in the report, not silently discarded.

## `exists_whitney_isotopy`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:40`

```lean
theorem exists_whitney_isotopy (m r : ℕ) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧ K ⊆ whitneyDom m η ∧
      ∃ Hs : ℝ → (Fin m → ℝ) → (Fin m → ℝ),
        ContDiff ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) ∧
        (∀ t, Function.Bijective (Hs t)) ∧ (∀ t y, Function.Bijective (fderiv ℝ (Hs t) y)) ∧
        (∀ t y, y ∉ K → Hs t y = y) ∧ (∀ t, t ≤ 0 → ∀ y, Hs t y = y) ∧
        (∀ t, 1 ≤ t → ∀ y, Hs t y = Hs 1 y) ∧
        ∀ y ∈ whitneyA m r, y ∈ whitneyDom m η → Hs 1 y ∉ whitneyB m r
```

## `dimH_whitney_bad_params_lt`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:2937`

```lean
theorem dimH_whitney_bad_params_lt (h6 : 6 ≤ n) (i₀ : Fin n) {Y A : Set (Fin 2 → ℝ)}
    (hY : IsOpen Y) (hA : IsOpen A) (hAY : A ⊆ Y) {G₀ : (Fin 2 → ℝ) → (Fin n → ℝ)}
    (hG₀ : ContDiffOn ℝ ∞ G₀ Y) {β : (Fin 2 → ℝ) → ℝ} (hβ : ContDiff ℝ ∞ β) (hβA : EqOn β 1 A)
    {d : ℕ} (hd : d + 3 < n) {ι : Type} [Countable ι] {U : ι → Set (Fin d → ℝ)}
    {g : ι → (Fin d → ℝ) → (Fin n → ℝ)} (hU : ∀ i, IsOpen (U i))
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (U i)) :
    dimH ({w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ¬ Function.Injective
        (fderiv ℝ (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ y' ∈ Y, y' ≠ y ∧
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) =
          G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ i, ∃ u ∈ U i,
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) = g i u}) <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ))
```

## `exists_whitney_generic_position`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:4615`

```lean
theorem exists_whitney_generic_position (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    (hreg : ∀ y ∈ W, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (h y)) {Q K U : Set (Fin 2 → ℝ)} (hQ : IsCompact Q)
    (hQW : Q ⊆ W) (hemb : isInjImmersionOn I h Q) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUW : U ⊆ W) {T : Set M} (hTc : IsClosed T) {d : ℕ}
    (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, y ∉ U → h' y = h y) ∧ (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧
      isInjImmersionOn I h' (Q ∪ K) ∧ ∀ y ∈ K, h' y ∉ T
```

## `exists_whitney_embedding`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:10826`

```lean
theorem exists_whitney_embedding (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    {N : Set (Fin 2 → ℝ)} {ψ₀ : (Fin 2 → ℝ) → M} (hN : whitneyBand r ⊆ N)
    (hcol : D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀) {W₁ N' : Set (Fin 2 → ℝ)}
    {ψ₁ : (Fin 2 → ℝ) → M} (hW₁ : IsOpen W₁) (hHW₁ : whitneyHalf ⊆ W₁)
    (hψ₁ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₁ W₁) (hψ₁c : ∀ y ∈ W₁, f (ψ₁ y) = c)
    (hN'o : IsOpen N') (hN' : whitneyBand (r / 4) ⊆ N') (hN'N : N' ⊆ N ∩ W₁)
    (hψ₁ψ₀ : ∀ y ∈ N', ψ₁ y = ψ₀ y)
    (havoidL : ℓ + 3 = n → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.leftSphere q hq ε c)
    (havoidR : ℓ = 2 → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.rightSphere p hp ε c) :
    ∃ (W₂ N'' : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M), IsOpen W₂ ∧ whitneyHalf ⊆ W₂ ∧
      ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W₂ ∧ (∀ y ∈ W₂, f (ψ y) = c) ∧
      IsOpen N'' ∧ whitneyBand (r / 8) ⊆ N'' ∧ N'' ⊆ N ∩ W₂ ∧ (∀ y ∈ N'', ψ y = ψ₀ y) ∧
      (∀ y ∈ whitneyHalf, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)) ∧
      InjOn ψ whitneyHalf ∧
      ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
        ψ y ∉ D.leftSphere q hq ε c ∧ ψ y ∉ D.rightSphere p hp ε c
```

## `exists_whitneyDisc`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:14610`

```lean
theorem exists_whitneyDisc (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1) (hne : w₁ ≠ w₂)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    Nonempty (B.D.WhitneyDisc B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂))))
```

## `exists_whitneyChart`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:14736`

```lean
theorem exists_whitneyChart (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    (hrm : ∀ x hx, B.D.rm x hx ^ 2 < B.c - B.α ∧ B.D.rm x hx ^ 2 < B.β - B.c)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ η κ : ℝ, 0 < η ∧ ∃ Ch : B.D.CollarChart B.c κ, Ch.U = whitneyDom (n - 1) η ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ) ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ) ∧
      Ch.φ (whitneyPt (n - 1) (-1)) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)) ∧
      Ch.φ (whitneyPt (n - 1) 1) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂))
```

## `whitney_removes_pair`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:14802`

```lean
theorem whitney_removes_pair (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {p q : M}
    (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) (htr : B.pairTransverse p q)
    {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    {η κ : ℝ} (hη : 0 < η) (Ch : B.D.CollarChart B.c κ) (hU : Ch.U = whitneyDom (n - 1) η)
    (hA : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ)
    (hB : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ)
    (hx₁ : Ch.φ (whitneyPt (n - 1) (-1)) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
    (hx₂ : Ch.φ (whitneyPt (n - 1) 1) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)))
    {K : Set (Fin (n - 1) → ℝ)} (hK : IsCompact K) (hKU : K ⊆ whitneyDom (n - 1) η)
    {H₁ : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)} (hH₁K : ∀ y, y ∉ K → H₁ y = y)
    (hH₁bij : Function.Bijective H₁)
    (hH₁ : ∀ y ∈ whitneyA (n - 1) ℓ, y ∈ whitneyDom (n - 1) η → H₁ y ∉ whitneyB (n - 1) ℓ)
    {Z : (x : M) → TangentSpace I x} (hZ : Ch.realizes K H₁ Z)
    (E : GradientLikeStrip I f a b B.crit) (hE : ∀ x, E.V x = B.D.V x + Z x)
    (hEchart : ∀ x hx, E.chart x hx = B.D.chart x hx) (hErm : ∀ x hx, E.rm x hx = B.D.rm x hx) :
    E.isSardTransverse p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      E.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 =
        B.D.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      (E.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard + 2 =
        (B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard
```

## `whitney_pair_removal`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Cancellation.lean:1428`

```lean
theorem whitney_pair_removal (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) (hlt : (B.count p q).natAbs < B.zerosCard p q)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ B' : BlockConfig I f a b ℓ, B'.crit = B.crit ∧ B'.pairTransverse p q ∧
      B'.count p q = B.count p q ∧ B'.zerosCard p q + 2 = B.zerosCard p q
```

## `exists_isolated`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Cancellation.lean:1536`

```lean
theorem exists_isolated [DecidableEq M] (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) (htr : B.pairTransverse p q)
    (hone : B.zerosCard p q = 1) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      ∃ a' b' : ℝ, a < a' ∧ b' < b ∧ (∀ x, g x = a' ∨ g x = b' → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x) ∧
        isCancellingPair I g a' b' p q
```

## `exists_single_zero`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Cancellation.lean:1777`

```lean
theorem exists_single_zero (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) (hidx : ∀ x ∈ B.crit, morseIndex I f x + 2 ≤ n)
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) (htr : B.pairTransverse p q)
    (hcount : (B.count p q).natAbs = 1) :
    ∃ B' : BlockConfig I f a b ℓ, B'.crit = B.crit ∧ B'.pairTransverse p q ∧
      B'.zerosCard p q = 1
```

## `exists_unit_count`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Cancellation.lean:1812`

```lean
theorem exists_unit_count (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (htr : B.transverse) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) (hV₀ : PathConnectedSpace (f ⁻¹' {a}))
    {p₀ : M} (hp₀ : p₀ ∈ B.lowerIndexCriticalPoints) (hgcd : ∃ v : M → ℤ, ∑ q ∈ B.upperIndexCriticalPoints, B.count p₀ q * v q = 1) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      ∃ B' : BlockConfig I g a b ℓ, B'.crit = B.crit ∧ B'.lowerIndexCriticalPoints = B.lowerIndexCriticalPoints ∧ B'.upperIndexCriticalPoints = B.upperIndexCriticalPoints ∧
        B'.transverse ∧ ∃ q ∈ B.upperIndexCriticalPoints, (B'.count p₀ q).natAbs = 1
```

## `middle_target`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Cancellation.lean:1848`

```lean
theorem middle_target (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (h6 : 6 ≤ n)
    {f : M → ℝ} {a b : ℝ} (hf : MorseStrip I f a b)
    (hidx : ∀ x, f x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x →
      2 ≤ morseIndex I f x ∧ morseIndex I f x + 2 ≤ n)
    (_hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a})))
    {p₀ : M} (hp₀ : f p₀ ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p₀) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧
      (∀ x, g x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x →
        DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∧ morseIndex I g x = morseIndex I f x) ∧
      ∃ p, f p ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f p ∧ ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g p
```

## `count_surjective`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Homology/MiddleHandleHomology.lean:5695`

```lean
theorem count_surjective (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (htr : B.transverse) (hℓ : 2 ≤ ℓ)
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    ∀ u : M → ℤ, ∃ v : M → ℤ, ∀ p ∈ B.lowerIndexCriticalPoints, ∑ q ∈ B.upperIndexCriticalPoints, B.count p q * v q = u p
```

## `exists_cancel_pair`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/FirstCancellation.lean:12`

```lean
theorem exists_cancel_pair (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [DecidableEq M]
    {f : M → ℝ} {a' b' : ℝ} {p q : M} (h : isCancellingPair I f a' b' p q) :
    ∃ g : M → ℝ, ModifiedWithin f a' b' g ∧ MorseStrip I g a' b' ∧
      ∀ x, g x ∈ Ioo a' b' → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g x
```

## `product_of_middle_indices`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Handle/MiddleHandles.lean:14`

```lean
theorem product_of_middle_indices (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (h6 : 6 ≤ n)
    {f : M → ℝ} {a b : ℝ} (hf : MorseStrip I f a b)
    (hidx : ∀ x, f x ∈ Ioo a b → DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x →
      2 ≤ morseIndex I f x ∧ morseIndex I f x + 2 ≤ n)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Φ '' (f ⁻¹' Iic a) = f ⁻¹' Iic b ∧ Φ '' (f ⁻¹' {a}) = f ⁻¹' {b}
```

## `hcobordism_strip`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Cobordism/HCobordism.lean:14`

```lean
theorem hcobordism_strip (I : ModelWithCorners ℝ (Fin n → ℝ) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (h6 : 6 ≤ n)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Φ '' (f ⁻¹' Iic a) = f ⁻¹' Iic b ∧ Φ '' (f ⁻¹' {a}) = f ⁻¹' {b}
```

## `hcobordism_strip_of_homotopyEquivInclusion`

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Cobordism/HCobordism.lean:67`

```lean
theorem hcobordism_strip_of_homotopyEquivInclusion (I : ModelWithCorners ℝ (Fin n → ℝ) H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (h6 : 6 ≤ n)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (he₀ : isHomotopyEquivInclusion (f ⁻¹' {a}) (f ⁻¹' Icc a b)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Φ '' (f ⁻¹' Iic a) = f ⁻¹' Iic b ∧ Φ '' (f ⁻¹' {a}) = f ⁻¹' {b}
```
