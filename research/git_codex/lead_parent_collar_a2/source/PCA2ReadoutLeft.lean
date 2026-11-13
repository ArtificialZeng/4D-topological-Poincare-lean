import PCA2ReadoutAgree
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace Poincare4D.ParentCollarLead.PCA2

theorem no_continuous_periodic_phase_lift (f : ℝ → ℝ) (hc : Continuous f)
    (hp : f 1 = f 0) (hl : ∀ t : ℝ, ∃ z : ℤ, f t = t + z) : False := by
  let g : ℝ → ℝ := fun t => f t-t
  have hg : Continuous g := hc.sub continuous_id
  have hv : f 0-1/2 ∈ Icc (g 1) (g 0) := by
    dsimp [g]
    rw [hp]
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg.continuousOn hv
  obtain ⟨z₀,h₀⟩ := hl 0
  obtain ⟨z,hz⟩ := hl t
  have hzv : (((z₀-z : ℤ) : ℝ)) = 1/2 := by
    dsimp [g] at he
    push_cast
    linarith only [h₀,hz,he]
  have hpos : 0 < z₀-z := by
    have hh : (0 : ℝ) < ((z₀-z : ℤ) : ℝ) := by rw [hzv]; norm_num
    exact_mod_cast hh
  have hlt : z₀-z < 1 := by
    have hh : (((z₀-z : ℤ) : ℝ)) < 1 := by rw [hzv]; norm_num
    exact_mod_cast hh
  omega

/-- Window-image continuity forces continuity along the full periodic closed core. -/
theorem windowReadout_core_continuous {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ)
    (hR : WindowReadoutContinuous C N R) :
    Continuous (fun t : ℝ => R (coreLoop sign k N t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let S := pieceMap C N ''
    (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow t)
  have ht : coreLoop sign k N t ∈ S :=
    ⟨coreParam t,⟨coreParam_parent C t,by simp [coreParam,SmoothStageLead.phaseWindow]⟩,
      pieceMap_coreLoop C N t⟩
  have hRR : ContinuousWithinAt R S (coreLoop sign k N t) := hR t _ ht
  have hnear : ∀ᶠ u in 𝓝 t, coreLoop sign k N u ∈ S := by
    have ho : IsOpen {u : ℝ | |u-t| < 1/4} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [ho.mem_nhds (by simp)] with u hu
    exact ⟨coreParam u,⟨coreParam_parent C u,hu⟩,pieceMap_coreLoop C N u⟩
  have hc : Tendsto (coreLoop sign k N) (𝓝 t) (𝓝 (coreLoop sign k N t)) :=
    (continuous_coreLoop sign k N).continuousAt.tendsto
  exact hRR.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc,hnear⟩)

/-- The ONE complex-valued readout requested in continuation 5 cannot have both properties.
The obstruction already lies on the genuine zero-depth closed core, independently of junction data. -/
theorem no_single_window_continuous_readout {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) :
    ¬ ∃ R : FiniteKinkPlumbing.Space sign → ℂ × ℂ,
      ReadoutLaw C N R ∧ WindowReadoutContinuous C N R := by
  rintro ⟨R,hleft,hcont⟩
  let f : ℝ → ℝ := fun t => (R (coreLoop sign k N t)).1.re
  have hc : Continuous f := Complex.continuous_re.comp
    (continuous_fst.comp (windowReadout_core_continuous C N R hcont))
  have hp : f 1 = f 0 := by dsimp [f]; rw [coreLoop_one_eq_zero sign k N]
  have hl : ∀ t : ℝ, ∃ z : ℤ, f t = t+z := by
    intro t
    have hh := (hleft (coreParam t) (coreParam_parent C t)).2.2
    rw [pieceMap_coreLoop C N t] at hh
    simpa only [f,coreParam,Complex.ofReal_re] using hh
  exact no_continuous_periodic_phase_lift f hc hp hl

/-- In particular the obstruction applies to the actual chosen preparation. -/
theorem no_produced_continuous_readout (hJ : junctionSmallTarget)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ¬ ∃ R : FiniteKinkPlumbing.Space sign → ℂ × ℂ,
      ReadoutLaw (chosenTube hJ sign k ε₀ hε₀).coordinates N R ∧
      WindowReadoutContinuous (chosenTube hJ sign k ε₀ hε₀).coordinates N R :=
  no_single_window_continuous_readout _ N

end Poincare4D.ParentCollarLead.PCA2
