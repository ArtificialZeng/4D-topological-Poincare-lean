import PCTSOffTubesReduction

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

/-- Fundamental injectivity gives injectivity on every actual negative window. -/
theorem negWindow_injective (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) :
    Function.Injective (fun q : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ₀ => producedMap hJ sign k N ε₀ hε₀ q) := by
  intro q q' he
  obtain ⟨hw, hi, z, hz⟩ := inj_of_fundamental hJ hI sign k N ε₀ hε₀ q q' q.2.1.1 q'.2.1.1 he
  have hq : |(q : Ambient).1.re - τ₀| < 1/4 := q.2.1.2
  have hq' : |(q' : Ambient).1.re - τ₀| < 1/4 := q'.2.1.2
  rw [abs_lt] at hq hq'
  have hl : (-1 : ℝ) < (z : ℝ) := by linarith
  have hu : (z : ℝ) < 1 := by linarith
  have hl' : (-1 : ℤ) < z := by exact_mod_cast hl
  have hu' : z < (1 : ℤ) := by exact_mod_cast hu
  have hz0 : z = 0 := by omega
  simp only [hz0, Int.cast_zero, add_zero] at hz
  apply Subtype.ext
  exact Prod.ext (Complex.ext hz.symm hi.symm) hw.symm

/-- Reverse compatibility forces uniqueness of the target coordinates on each overlap. -/
theorem compatOn_target_unique {S R : Set Ambient} {X : Type*} {f : S → X} {g : R → X}
    (h : compatOn f g) (p : S) (q q' : R) (he : f p = g q) (he' : f p = g q') : q = q' := by
  obtain ⟨τ, _, hτ⟩ := h
  exact Subtype.ext ((hτ p q he).trans (hτ p q' he').symm)

/-- Negative cone points use the original canonical port disk chart. -/
theorem cone_disk_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) (hlo : 0 ≤ jSide j * (q.1.re - jTau j))
    (hhi : jSide j * (q.1.re - jTau j) < T.coordinates.η) :
    ∃ hd : jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) ∈ diskSource (k,j),
      pieceMap T.coordinates N q = diskChart sign (k,j) ⟨_, hd⟩ := by
  have hr : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    unfold regDepth
    exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)])
  obtain ⟨h, he⟩ := pieceMap_cone_formula T.coordinates N j q hq hr hlo hhi
  have hint : cdisk sign (k,j) ⟨_,h⟩ ∈ blockInterior sign := by
    change cdisk sign (k,j) ⟨_,h⟩ ∉ FiniteKinkBoundary.boundarySet sign
    intro hb
    have hz := (cone_point_boundary T j q hq hlo hhi h).mp hb
    linarith
  have hd : jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) ∈ diskSource (k,j) :=
    ⟨h.2.1, (cdisk_interior_iff sign (k,j) ⟨_,h⟩).mp hint⟩
  exact ⟨hd, he.trans (cdisk_eq_diskChart sign (k,j) ⟨_,h⟩ hd)⟩

/-- Both actual canonical block transitions on any negative cone subset with the
stated angular-window bounds. No substitute inverse chart is used. -/
theorem cone_canonical_compat {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (S : Set Ambient)
    (hS : ∀ q ∈ S,
      q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε ∧
      q.1.im < 0 ∧ 0 ≤ jSide j * (q.1.re - jTau j) ∧
      jSide j * (q.1.re - jTau j) < T.coordinates.η ∧
      jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q))
    (i : Option (FiniteKinkPorts.Label n)) :
    compatOn (fun q : S => pieceMap T.coordinates N q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => pieceMap T.coordinates N q) := by
  let F := jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η
  let D := jDisk (sign k) (FiniteKinkPorts.center (k,j))
  let U := junctionNeg j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η
  have hU : ∀ q ∈ S, q ∈ U := by
    intro q hq
    obtain ⟨hp, hn, hlo, hhi, _⟩ := hS q hq
    have hx : |q.1.re - jTau j| < T.coordinates.η := by
      cases j <;> simp only [jSide, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hlo hhi
      · rw [abs_of_nonneg hlo]; exact hhi
      · rw [abs_of_nonpos (by linarith)]; linarith
    refine ⟨⟨hx, ?_, hp.1.2.1.trans T.disk_lt, Or.inl hn⟩, hn⟩
    have he := T.small.epsilon_bound
    have hη := T.small.data.η_pos
    exact hp.1.1.trans_le (by change T.small.data.ε ≤ T.small.data.η; linarith)
  have hF : ContDiffOn ℝ ∞ F U := (T.small.data.good j).1.mono inter_subset_left
  obtain ⟨hEmb, Q, hQ, hQl⟩ := uniform_neg_chart T.small.data j
  have hFo : IsOpen (F '' U) := by
    have he : F '' U = range (fun q : U => F q) := by ext y; simp
    rw [he]
    exact hEmb.isOpen_range
  have hQa : ∀ q ∈ S, ContDiffAt ℝ ∞ Q (F q) := by
    intro q hq
    exact hQ.contDiffAt (hFo.mem_nhds ⟨q, hU q hq, rfl⟩)
  have hDa : ∀ q ∈ S, ContDiffAt ℝ ∞ (fun q => D (F q)) q := by
    intro q hq
    exact (contDiff_jDisk _ _).contDiffAt.comp q
      (hF.contDiffAt ((isOpen_junctionNeg _ _ _ _).mem_nhds (hU q hq)))
  obtain ⟨τ₁, hτ₁, he₁⟩ := (blockFamily sign).trans i (some (k,j))
  obtain ⟨τ₂, hτ₂, he₂⟩ := (blockFamily sign).trans (some (k,j)) i
  have hform : ∀ q : S, ∃ hd : D (F q) ∈ diskSource (k,j),
      pieceMap T.coordinates N q = diskChart sign (k,j) ⟨D (F q), hd⟩ := by
    intro q
    obtain ⟨hp, hn, hlo, hhi, _⟩ := hS q q.2
    exact cone_disk_formula T N j q hp hn hlo hhi
  constructor
  · refine compatOn_of_pointwise (τ₂ ∘ D ∘ F) fun q p he => ?_
    obtain ⟨hd, hformq⟩ := hform q
    have hb : blockMap sign (some (k,j)) ⟨D (F q), hd⟩ = blockMap sign i p := by
      apply Subtype.ext
      exact hformq.symm.trans he
    exact ⟨hτ₂.contDiffAt.comp (q : Ambient) (hDa q q.2), he₂ _ _ hb⟩
  · refine compatOn_of_pointwise (Q ∘ jDiskInv (sign k) (FiniteKinkPorts.center (k,j)) ∘ τ₁)
      fun p q he => ?_
    obtain ⟨hd, hformq⟩ := hform q
    have hb : blockMap sign i p = blockMap sign (some (k,j)) ⟨D (F q), hd⟩ := by
      apply Subtype.ext
      exact he.trans hformq
    have ht : D (F q) = τ₁ p := he₁ _ _ hb
    have hOK := (hS q q.2).2.2.2.2
    have hDi : ContDiffAt ℝ ∞ (jDiskInv (sign k) (FiniteKinkPorts.center (k,j))) (τ₁ p) := by
      rw [← ht]
      exact cda_jDiskInv _ _ (jDisk_mem_dom _ _ hOK)
    have hinv : jDiskInv (sign k) (FiniteKinkPorts.center (k,j)) (τ₁ p) = F q := by
      rw [← ht]
      exact jDiskInv_jDisk _ _ hOK
    constructor
    · have hQa' := hQa q q.2
      rw [← hinv] at hQa'
      exact hQa'.comp (p : Ambient) (hDi.comp (p : Ambient) hτ₁.contDiffAt)
    · change (q : Ambient) = Q (jDiskInv (sign k) (FiniteKinkPorts.center (k,j)) (τ₁ p))
      rw [hinv]
      exact (hQl q (hU q q.2)).symm

end PCTS
end Poincare4D.ParentCollarLead
