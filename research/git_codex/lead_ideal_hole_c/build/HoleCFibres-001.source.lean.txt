import HoleCSmallness

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient)

variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {L : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]

/-- Any pair separated by `qc` and identified by `qm` is a radial pair at a ratio other than one. -/
theorem holeCFactor_separated_pair (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    (qm : ↥coreK → Xm) (hqm : IsHoleModQuotient P θ e p L qm)
    (a : Xc → Xm) (haq : ∀ x, a (qc x) = qm x)
    {x y : ↥coreK} (hne : qc x ≠ qc y) (heq : a (qc x) = a (qc y)) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ L ∧ lam ≠ 1 ∧
      ∃ X ∈ faceModel e, ∃ Y ∈ faceModel e,
        (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X) (lift4 (pathMap p) Y)) ∧
        (x : Ambient) = holeRay e p lam X ∧ (y : Ambient) = holeRay e p lam Y := by
  have hrel := (hqm.2.2 x y).1 ((haq x).symm.trans (heq.trans (haq y)))
  rcases hrel with hxy | hD | ⟨lam, h0, hL, X, hX, Y, hY, hs, hx, hy⟩
  · exact (hne (congrArg qc (Subtype.ext hxy))).elim
  · exact (hne ((hqc.2.2 x y).2 (Or.inr (Or.inl hD)))).elim
  · refine ⟨lam, h0, hL, ?_, X, hX, Y, hY, hs, hx, hy⟩
    intro hl
    apply hne
    apply (hqc.2.2 x y).2
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [hx, hl]
      exact holeRay_mem_closedHole e p hX.1 (face_height_mem hX) (by norm_num) le_rfl
    · simpa only [hx, hy, hl, holeRay_one] using hs

/-- The entire factor fibre through a radial class has exactly that ratio and that face class. -/
theorem holeCFactor_radial_fibre {r₀ : ℝ} (hr : r₀ ≤ 2)
    (hLr : L ≤ 1 + (2 - r₀) / 4) (hL2 : L ≤ 2)
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀)
    (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    (qm : ↥coreK → Xm) (hqm : IsHoleModQuotient P θ e p L qm)
    (a : Xc → Xm) (haq : ∀ x, a (qc x) = qm x)
    {lam : ℝ} (h0 : 0 < lam) (hL : lam ≤ L) {X : Ambient} (hX : X ∈ faceModel e)
    (hsX : ∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X) (lift4 (pathMap p) X))
    (hXD : holeRay e p lam X ∉ placedDisk p (θ e p)) :
    a ⁻¹' {a (holeCParam qc e p lam X)} =
      {z | ∃ Z ∈ faceModel e,
        (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X) (lift4 (pathMap p) Z)) ∧
        z = holeCParam qc e p lam Z} := by
  have hXr := face_norm_le hmargin hX hsX
  have hcoreX := holeRay_mem_coreK_nonneg (p := p) hr h0.le (hL.trans hLr) (hL.trans hL2) hX hXr
  ext z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := hqc.2.1 z
    have hqeq : qm (coreProj (holeRay e p lam X)) = qm w := by
      rw [← haq, ← haq]
      exact hz.symm
    have hrel := (hqm.2.2 (coreProj (holeRay e p lam X)) w).1 hqeq
    rw [coreProj_of_mem hcoreX] at hrel
    rcases hrel with hEq | hD | ⟨lam', h0', hL', X', hX', Y', hY', hs', hx', hw'⟩
    · refine ⟨X, hX, hsX, ?_⟩
      change qc w = qc (coreProj (holeRay e p lam X))
      congr 1
      apply Subtype.ext
      rw [coreProj_of_mem hcoreX]
      exact hEq.symm
    · exact (hXD hD.1).elim
    · have hXr' := face_norm_le hmargin hX' (fun n => ssp_left (hs' n))
      have he := holeRay_inj e p hr hLr h0 hL h0' hL' hX hX' hXr hXr' hx'
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨Y', hY', hs', ?_⟩
      have hYr := face_norm_le hmargin hY' (fun n => ssp_left (ssp_symm (hs' n)))
      have hcoreY := holeRay_mem_coreK_nonneg (p := p) hr h0.le (hL.trans hLr) (hL.trans hL2) hY' hYr
      change qc w = qc (coreProj (holeRay e p lam Y'))
      congr 1
      apply Subtype.ext
      rw [coreProj_of_mem hcoreY]
      exact hw'
  · rintro ⟨Z, hZ, hs, rfl⟩
    have hZr := face_norm_le hmargin hZ (fun n => ssp_left (ssp_symm (hs n)))
    have hcoreZ := holeRay_mem_coreK_nonneg (p := p) hr h0.le (hL.trans hLr) (hL.trans hL2) hZ hZr
    change a (qc (coreProj _)) = a (qc (coreProj _))
    rw [haq, haq]
    apply (hqm.2.2 _ _).2
    rw [coreProj_of_mem hcoreZ, coreProj_of_mem hcoreX]
    exact Or.inr (Or.inr ⟨lam, h0, hL, Z, hZ, X, hX, fun n => ssp_symm (hs n), rfl, rfl⟩)

end Poincare4D.IdealDesign
