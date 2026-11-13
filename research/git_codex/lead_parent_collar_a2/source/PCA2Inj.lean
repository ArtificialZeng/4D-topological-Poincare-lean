import PCA2SmallChoice

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- The still-open cross-piece injection problem, only on the actual produced fundamental domain. -/
def FundamentalInjectivityProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (q q' : ℂ × ℂ),
    q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε →
    q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε →
    (0 ≤ q.1.re ∧ q.1.re < 1) → (0 ≤ q'.1.re ∧ q'.1.re < 1) →
    producedMap hJ sign k N ε₀ hε₀ q = producedMap hJ sign k N ε₀ hε₀ q' → q = q'

theorem phaseReduce_idem (q : ℂ × ℂ) : phaseReduce (phaseReduce q) = phaseReduce q := by
  apply phaseReduce_self
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rawPoint_congr {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) {q q' : ℂ × ℂ} (h : q = q')
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : 0 ≤ q'.1.re ∧ q'.1.re < 1) :
    rawPoint C N q hq ht = rawPoint C N q' hq' ht' := by
  subst q'
  rfl

theorem pieceMap_phaseReduce {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ) : pieceMap C N (phaseReduce q) = pieceMap C N q := by
  by_cases h : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε
  · have hR := (phaseReduce_parent q).mpr h
    have hRR := (phaseReduce_parent (phaseReduce q)).mpr hR
    unfold pieceMap
    rw [dite_eq_left hRR, dite_eq_left hR]
    exact rawPoint_congr C N (phaseReduce_idem q) hRR hR _ _
  · have hR : ¬ phaseReduce q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε :=
      fun hx => h ((phaseReduce_parent q).mp hx)
    have hRR : ¬ phaseReduce (phaseReduce q) ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε :=
      fun hx => hR ((phaseReduce_parent (phaseReduce q)).mp hx)
    simp only [pieceMap, dite_eq_right hRR, dite_eq_right hR]

/-- All integer-shift bookkeeping is proved; the sole injection input is the fundamental domain. -/
theorem inj_of_fundamental (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε)
    (heq : producedMap hJ sign k N ε₀ hε₀ q = producedMap hJ sign k N ε₀ hε₀ q') :
    q'.2 = q.2 ∧ q'.1.im = q.1.im ∧ ∃ z : ℤ, q'.1.re = q.1.re + z := by
  let T := chosenTube hJ sign k ε₀ hε₀
  have hphase : phaseReduce q = phaseReduce q' := hI n sign k N ε₀ hε₀ _ _
    ((phaseReduce_parent q).mpr hq) ((phaseReduce_parent q').mpr hq')
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (by simpa only [producedMap, pieceMap_phaseReduce] using heq)
  have hz := congrArg (fun x : ℂ × ℂ => x.2) hphase
  have him := congrArg (fun x : ℂ × ℂ => x.1.im) hphase
  have hre := congrArg (fun x : ℂ × ℂ => x.1.re) hphase
  refine ⟨hz.symm, him.symm, ⌊q'.1.re⌋ - ⌊q.1.re⌋, ?_⟩
  simp only [phaseReduce, Int.fract] at hre
  push_cast
  linarith only [hre]

/-- Inside a single regularized cone, quotient injection reduces to the supplied polar injection.
The angular-window estimates are explicit hypotheses, not silently assumed. -/
theorem cone_block_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hb : q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η)
    (hb' : q' ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η)
    (hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2)
    (hd' : 0 < regDepth T.coordinates.lam (-q'.1.im) q'.2)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < T.coordinates.η)
    (hlo' : 0 ≤ jSide j * (q'.1.re - jTau j)) (hhi' : jSide j * (q'.1.re - jTau j) < T.coordinates.η)
    (hOK : jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q))
    (hOK' : jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q'))
    (heq : pieceMap T.coordinates N q = pieceMap T.coordinates N q') : q = q' := by
  obtain ⟨h, he⟩ := pieceMap_cone_formula T.coordinates N j q hq hd hlo hhi
  obtain ⟨h', he'⟩ := pieceMap_cone_formula T.coordinates N j q' hq' hd' hlo' hhi'
  have hsub := (cdisk_injective sign (k,j)) (he.symm.trans (heq.trans he'))
  have hdisk := congrArg Subtype.val hsub
  have hpolar := jDisk_injOn (sign k) (FiniteKinkPorts.center (k,j)) hOK hOK' hdisk
  exact (T.small.data.good j).2.1 ⟨hb,hq.2⟩ ⟨hb',hq'.2⟩ hpolar

end PCA2
end Poincare4D.ParentCollarLead
