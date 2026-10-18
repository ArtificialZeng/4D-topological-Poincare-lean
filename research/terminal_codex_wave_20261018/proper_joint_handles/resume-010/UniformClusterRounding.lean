import NativeRoundingData

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeFiniteCluster
open NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment

-- Numerical proof adapted from the private real-parameter lemma in the native
-- Attachment/SublevelTransport source; no boundaryless geometry is imported.
theorem rounding_parameters_with_scales (R R' a : ℝ)
    (hRpos : 0 < R) (ha : 0 < a) (haR : a ≤ R ^ 2 / 16) (hRR' : R < R') :
    ∃ ε r δ θ R₀ R₀' R₁' R₁'' η ε₀ η' R₁ : ℝ,
      0 < ε ∧ 0 < ε₀ ∧ 0 < δ ∧ δ < r ^ 2 ∧ 0 < r ∧ 0 < θ ∧ θ < r ^ 2 ∧
      R₀' < R₁' ∧ 0 ≤ R₀ ∧ R₀ < R ∧ 0 ≤ R₀' ∧
      2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2 ∧ 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2 ∧
      40 * δ < R₁' ^ 2 - R₀' ^ 2 ∧
      2 * ε₀ < min (min ε (r ^ 2 / 2)) ((r ^ 2 - δ) / 2) ∧
      R₁' < R₁'' ∧ R₁' ≤ R ∧ R₁'' ≤ R ∧ R₁'' ≤ R' ∧
      ε + 2 * ε₀ ≤ a ∧ r ^ 2 + δ ≤ 2 * η ∧ 2 * ε₀ < η ∧
      Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R ∧
      Real.sqrt (2 * ε + 2 * r ^ 2) < R / 2 ∧
      r ^ 2 + 2 * ε + δ ≤ (R / 2) ^ 2 ∧
      2 * (R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2 ∧
      0 < η ∧ ε ≤ a ∧
      0 < η' ∧ 2 * η' ≤ r ^ 2 - θ ∧ η' < ε ∧
      R₀ < R₁ ∧ R₁ ≤ R ∧ R₁ ≤ R' ∧ 2 * R₀ < R₁ ∧
      R₀ < R₁' ∧ R₁' < R ∧
      ε = a/4 ∧ r = Real.sqrt a/2 ∧ δ = a/20 ∧ θ = a/20 ∧ ε₀ = a/200 := by
  classical
  let ε := a / 4
  let s := Real.sqrt a
  let r := s / 2
  let δ := a / 20
  let θ := a / 20
  let η := a / 4
  let ε₀ := a / 200
  let η' := a / 20
  let R₀ := Real.sqrt (2 * a)
  let R₀' := R₀
  let R₁ := R
  let R₁' := 3 * R / 4
  let R₁'' := 7 * R / 8
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg a
  have hsq : s ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
  have hr2 : r ^ 2 = a / 4 := by
    dsimp [r]
    rw [div_pow, hsq]
    norm_num
  have hR0sq : R₀ ^ 2 = 2 * a := by
    dsimp [R₀]
    exact Real.sq_sqrt (by positivity : 0 ≤ 2 * a)
  have h2εr : 2 * ε + 2 * r ^ 2 = a := by
    dsimp [ε]
    rw [hr2]
    ring
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδr : δ < r ^ 2 := by
    dsimp [δ]
    rw [hr2]
    linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθr : θ < r ^ 2 := by
    dsimp [θ]
    rw [hr2]
    linarith
  have hR0 : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hR0' : 0 ≤ R₀' := by dsimp [R₀']; positivity
  have hR0lt : R₀ < R := by
    have hsq' : R₀ ^ 2 < R ^ 2 := by
      rw [hR0sq]
      linarith [haR, hR2pos]
    have habs : |R₀| < |R| := sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg hR0, abs_of_nonneg (le_of_lt hRpos)] at habs
  have hR : R₀' < R₁' := by
    dsimp [R₁']
    have hsq' : R₀' ^ 2 < (3 * R / 4) ^ 2 := by
      rw [hR0sq]
      ring_nf
      linarith [haR, hR2pos]
    have habs : |R₀'| < |3 * R / 4| := sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg hR0', abs_of_nonneg (by linarith : 0 ≤ 3 * R / 4)] at habs
  have hR₁₂ : R₁' < R₁'' := by
    dsimp [R₁', R₁'']
    linarith
  have hR₁₂R : R₁' ≤ R := by
    dsimp [R₁']
    linarith
  have hR₁₂R'' : R₁'' ≤ R := by
    dsimp [R₁'']
    linarith
  have hR₁₂R''' : R₁'' ≤ R' := by
    dsimp [R₁'']
    linarith
  have hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2 := by
    rw [hR0sq, hr2]
    dsimp [ε, δ]
    linarith
  have hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2 := by
    exact hbig
  have hδR : 40 * δ < R₁' ^ 2 - R₀' ^ 2 := by
    dsimp [δ, R₁']
    rw [hR0sq]
    ring_nf
    linarith [haR, hR2pos]
  have hε₀le₁ : min ε (r ^ 2 / 2) = r ^ 2 / 2 := by
    rw [hr2]
    dsimp [ε]
    apply min_eq_right
    linarith
  have hε₀le₂ : min (r ^ 2 / 2) ((r ^ 2 - δ) / 2) = (r ^ 2 - δ) / 2 := by
    rw [hr2]
    dsimp [δ]
    apply min_eq_right
    linarith
  have hε₀le : 2 * ε₀ < min (min ε (r ^ 2 / 2)) ((r ^ 2 - δ) / 2) := by
    rw [hε₀le₁, hε₀le₂, hr2]
    dsimp [ε₀, δ]
    linarith
  have hη : r ^ 2 + δ ≤ 2 * η := by
    rw [hr2]
    dsimp [δ, η]
    linarith
  have hηε₀ : 2 * ε₀ < η := by
    dsimp [ε₀, η]
    linarith
  have hηpos : 0 < η := by dsimp [η]; linarith
  have haε : ε + 2 * ε₀ ≤ a := by
    dsimp [ε, ε₀]
    linarith
  have hεa : ε ≤ a := by
    dsimp [ε]
    linarith
  have hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ R := by
    rw [h2εr]
    have hsq' : (Real.sqrt a) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt ha)]
      linarith [haR, hR2pos]
    exact le_of_sq_le_sq hsq' (le_of_lt hRpos)
  have hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < R / 2 := by
    rw [h2εr]
    have hsq' : (Real.sqrt a) ^ 2 < (R / 2) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt ha)]
      linarith [haR, hR2pos]
    have habs : |Real.sqrt a| < |R / 2| := sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg (Real.sqrt_nonneg a),
      abs_of_nonneg (by linarith : 0 ≤ R / 2)] at habs
  have hRbig : r ^ 2 + 2 * ε + δ ≤ (R / 2) ^ 2 := by
    rw [hr2]
    dsimp [ε, δ]
    ring_nf
    linarith [haR, hR2pos]
  have hR₁big : 2 * (R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2 := by
    dsimp [ε, R₁']
    ring_nf
    linarith [ha, hR2pos]
  have hη' : 0 < η' := by dsimp [η']; linarith
  have hηθ : 2 * η' ≤ r ^ 2 - θ := by
    rw [hr2]
    dsimp [η', θ]
    linarith
  have hηε : η' < ε := by
    dsimp [η', ε]
    linarith
  have hR0lt1 : R₀ < R₁ := by
    dsimp [R₁]
    exact hR0lt
  have hR1R : R₁ ≤ R := by
    dsimp [R₁]
    linarith
  have hR1R' : R₁ ≤ R' := by dsimp [R₁]; exact le_of_lt hRR'
  have h2R0lt1 : 2 * R₀ < R₁ := by
    dsimp [R₁]
    have hsq' : (2 * R₀) ^ 2 < R ^ 2 := by
      rw [mul_pow, hR0sq]
      ring_nf
      linarith [haR, hR2pos]
    have habs : |2 * R₀| < |R| := sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg (mul_nonneg (by norm_num) hR0),
      abs_of_nonneg (le_of_lt hRpos)] at habs
  have hR0ltf : R₀ < R₁' := by
    dsimp [R₁']
    have hsq' : R₀ ^ 2 < (3 * R / 4) ^ 2 := by
      rw [hR0sq]
      ring_nf
      linarith [haR, hR2pos]
    have habs : |R₀| < |3 * R / 4| := sq_lt_sq.mp hsq'
    rwa [abs_of_nonneg hR0, abs_of_nonneg (by linarith : 0 ≤ 3 * R / 4)] at habs
  have hR₁₂R' : R₁' < R := by
    dsimp [R₁']
    linarith
  exact ⟨ε, r, δ, θ, R₀, R₀', R₁', R₁'', η, ε₀, η', R₁,
    hε, hε₀, hδ, hδr, hr, hθ, hθr, hR, hR0, hR0lt, hR0', hbig, hbig', hδR, hε₀le,
    hR₁₂, hR₁₂R, hR₁₂R'', hR₁₂R''', haε, hη, hηε₀, hεr, hεr', hRbig, hR₁big, hηpos, hεa,
    hη', hηθ, hηε, hR0lt1, hR1R, hR1R', h2R0lt1, hR0ltf, hR₁₂R',rfl,rfl,rfl,rfl,rfl⟩



/-- Prescribed scales, rather than unrelated existential choices at each point. -/
theorem exists_roundingData_with_scales
    {n k : ℕ} {hk : k≤n} {c : ℝ} {H X : Type*}
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {g : X→ℝ}
    (D : MorseChart n k hk c I g) {a b : ℝ}
    (hb : 0<b) (hba : b≤a) (hbR : b≤(roundingChart D).R^2/16) :
    ∃ q : RoundingData (roundingChart D) a,
      q.ε=b/4 ∧ q.r=Real.sqrt b/2 ∧ q.δ=b/20 ∧ q.θ=b/20 ∧ q.τ=b/200 := by
  let D' := roundingChart D
  obtain ⟨ε,r,δ,θ,R₀,R₀',R₁',R₁'',η,ε₀,η',R₁,
    hε,hε₀,hδ,hδr,hr,hθ,hθr,hR,hR0,hR0lt,hR0',hbig,hbig',hδR,hthin,
    hR12,hR1R,hR2R,hR2S,hwidth,hη,hητ,hhandle,hhandle',hhalf,houter,
    hηpos,hεa,hη'pos,hηθ,hηε,hR01,hR1le,hR1smooth,h2R0,hR0f,hR1lt,
    eε,er,eδ,eθ,eτ⟩ :=
    rounding_parameters_with_scales D'.R D'.smoothRadius b D'.radius_pos hb hbR
      (roundingChart_radius_lt D)
  exact ⟨⟨ε,r,δ,θ,R₀',R₁',R₁'',ε₀,hε,hr,hδ,hθ,hε₀,hδr,hθr,hR0',hR.trans hR1lt,
    hR,hR12,hR2R,hR2S,hbig',hδR,hthin,hwidth.trans hba,
    hhandle,hhandle',hhalf,houter⟩, eε,er,eδ,eθ,eτ⟩

/-- A common positive scale for every chart of an actual finite nonempty family.
There is no restriction on equality of critical values or on the Morse indices. -/
theorem exists_uniform_roundings
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {k : ι→ℕ} {hk : ∀i,k i≤n} {c : ι→ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {g : X→ℝ}
    (D : ∀i,MorseChart n (k i) (hk i) (c i) I g) {a : ℝ} (ha : 0<a) :
    ∃ b : ℝ, 0<b ∧ b≤a ∧
      ∃ q : ∀i,RoundingData (roundingChart (D i)) a,
        ∀i,(q i).ε=b/4 ∧ (q i).r=Real.sqrt b/2 ∧ (q i).δ=b/20 ∧
          (q i).θ=b/20 ∧ (q i).τ=b/200 := by
  classical
  let L : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι => (roundingChart (D i)).R^2/16)
  have hL : 0<L := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : ι => (roundingChart (D i)).R^2/16)
    change 0 < Finset.univ.inf' Finset.univ_nonempty _
    rw [he]
    have h := (roundingChart (D i)).radius_pos
    positivity
  let b := min a L
  have hb : 0<b := lt_min ha hL
  have hbi : ∀i,b≤(roundingChart (D i)).R^2/16 := fun i =>
    (min_le_right a L).trans (Finset.inf'_le _ (Finset.mem_univ i))
  choose q hq using fun i => exists_roundingData_with_scales (D i) hb (min_le_left a L) (hbi i)
  exact ⟨b,hb,min_le_left a L,q,hq⟩

end Poincare4D.NativeFiniteCluster
