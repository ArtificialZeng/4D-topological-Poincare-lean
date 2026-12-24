import Submission.P4D.Port436
import Submission.P4D.TopCellShell
import Submission.P4D.ModelIsotopy
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair
open DSTopCellShell

namespace DS026

theorem topCellShellIsotopy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∀ (h4 : Module.finrank ℝ E = 4) (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
      (hR : DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifoldWithBoundary 4 R)
      (s : Finset E) (hs : s ∈ R.faces)
      (hsB : s ∉ (DifferentialGeometry.Topology.PiecewiseLinear.boundaryComplex 4 R).faces)
      (hcard : s.card = 5) (V : TopologicalSpace.Opens E)
      (htrace : EdwardsKirbyDerivedHandlePair.lowerTrace R s ⊆ V)
      (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2),
      ∃ c : OpenPartialHomeomorph E4 E,
        c.source = univ ∧
        c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
        c '' sphere (0 : E4) 1 = EdwardsKirbyDerivedHandlePair.lowerTrace R s ∧
        c '' closedBall (0 : E4) (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
        ∃ Ht : unitInterval → E ≃ₜ E,
          Continuous (fun z : unitInterval × E => Ht z.1 z.2) ∧
          Continuous (fun z : unitInterval × E => (Ht z.1).symm z.2) ∧
          Ht 0 = Homeomorph.refl E ∧
          (∀ t, Ht t '' (derivedNeighborhoodCell R s).space = (derivedNeighborhoodCell R s).space) ∧
          Ht 1 '' ((derivedNeighborhoodCell R s).space \ c '' closedBall (0 : E4) ρ) ⊆ V ∧
          (∃ K : Set E, IsCompact K ∧ K ⊆ interior (derivedNeighborhoodCell R s).space ∧
            ∀ t x, x ∉ K → Ht t x = x) ∧
          (∃ O : TopologicalSpace.Opens E, EdwardsKirbyDerivedHandlePair.lowerTrace R s ⊆ O ∧
            ∀ t x, x ∈ O → Ht t x = x) := by
  intro h4 R hRinst hR s hs hsB hcard V htrace ρ hρ hρhalf
  -- the chart
  obtain ⟨c, hcsrc, hcball, hcsphere, hc2ρ⟩ :=
    exists_top_cell_chart (s := s) h4 R hR hs hsB hcard V htrace ρ hρ hρhalf
  have hc_open : Topology.IsOpenEmbedding (c : E4 → E) := c.isOpenEmbedding hcsrc
  have hc : Continuous (c : E4 → E) := hc_open.continuous
  have hρ1 : ρ < 1 := by linarith
  have hsphereV : (c : E4 → E) '' (sphere (0 : E4) 1) ⊆ (V : Set E) := by
    rw [hcsphere]
    exact htrace
  obtain ⟨a, hρa, ha1, haV⟩ := exists_shell_radius hc V.isOpen hsphereV hρ hρ1
  set b := (a + 1) / 2 with hbdef
  have hab : a < b := by rw [hbdef]; linarith
  have hb1 : b < 1 := by rw [hbdef]; linarith
  have hb0 : (0 : ℝ) ≤ b := by rw [hbdef]; linarith
  -- the explicit compression
  set δ := ρ / 2 with hδdef
  set η := (δ + ρ) / 2 with hηdef
  set cc := (η - δ) / (a - δ) with hccdef
  set dd := (b - η) / (b - a) with hdddef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hη : 0 < η := by rw [hηdef, hδdef]; linarith
  have hcc : 0 < cc := by
    rw [hccdef]
    apply div_pos
    · rw [hηdef, hδdef]; linarith
    · linarith
  have hccR : cc * (a - δ) = η - δ := by
    rw [hccdef]
    have hne : a - δ ≠ 0 := by linarith
    field_simp
  have hdd : 0 < dd := by
    rw [hdddef]
    apply div_pos
    · rw [hηdef]; linarith
    · linarith
  have hddS : dd * (b - a) = b - η := by
    rw [hdddef]
    have hne : b - a ≠ 0 := by linarith
    field_simp
  let e : E4 ≃ₜ E4 :=
    (radialStretchHomeomorph δ cc hδ hcc).trans
      ((radialStretchHomeomorph η (dd / cc) hη (div_pos hdd hcc)).trans
        (radialStretchHomeomorph b dd⁻¹ (by linarith) (inv_pos.mpr hdd)))
  have hδε : δ < ρ := by rw [hδdef]; linarith
  have hηε : η < ρ := by rw [hηdef, hδdef]; linarith
  have hηS : η < b := by rw [hηdef]; linarith
  have hfix_out : ∀ x : E4, b ≤ ‖x‖ → e x = x := by
    intro x hx
    exact compression_outer_fixed (E := E4) hδ hη (by linarith : (0:ℝ) < b) hcc hdd hccR hddS
      hηdef hδε hηε hρa hab (x := x) hx
  have hsymm_fix : ∀ x : E4, b ≤ ‖x‖ → e.symm x = x := by
    intro x hx
    have h := hfix_out x hx
    have h2 : e.symm x = e.symm (e x) := by rw [h]
    calc e.symm x = e.symm (e x) := h2
      _ = x := e.symm_apply_apply x
  -- the model isotopy
  obtain ⟨Hm, hcont, hcont_inv, h0, h1, hfixall⟩ :=
    exists_model_isotopy (e := e) (b := b) hb0 hsymm_fix
  let Ht' : unitInterval → E4 ≃ₜ E4 := fun t => Hm (t : ℝ)
  have hHt'cont : Continuous (fun p : unitInterval × E4 => Ht' p.1 p.2) :=
    hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hHt'cont_inv : Continuous (fun p : unitInterval × E4 => (Ht' p.1).symm p.2) :=
    hcont_inv.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hfixK : ∀ (t : unitInterval) (y : E4), y ∉ closedBall (0 : E4) b → Ht' t y = y := by
    intro t y hy
    rw [mem_closedBall, not_le] at hy
    exact (hfixall (t : ℝ)).1 (by
      rw [mem_compl_iff, mem_ball, not_lt]
      exact le_of_lt hy)
  -- the parametric extension through the chart
  obtain ⟨F, hFapply, hFout, hFcont, hFcont_inv, hFid⟩ :=
    exists_homeomorph_extension_family_of_isOpenEmbedding (j := (c : E4 → E)) hc_open Ht'
      (K := closedBall (0 : E4) b) (isCompact_closedBall (0 : E4) b) hfixK hHt'cont hHt'cont_inv
  refine ⟨c, hcsrc, hcball, hcsphere, hc2ρ, F, hFcont, hFcont_inv, ?_, ?_, ?_, ?_, ?_⟩
  · -- identity at time zero
    have hHt0 : Ht' 0 = Homeomorph.refl E4 := by
      show Hm ((0 : unitInterval) : ℝ) = Homeomorph.refl E4
      rw [show ((0 : unitInterval) : ℝ) = (0 : ℝ) from rfl]
      exact h0
    rw [hFid 0 hHt0]
  · -- same-cell preservation at every time
    intro t
    rw [← hcball]
    have hfix₁ : ∀ x : E4, b ≤ ‖x‖ → Ht' t x = x := by
      intro x hx
      exact (hfixall (t : ℝ)).1 (by
        show x ∈ (ball (0 : E4) b)ᶜ
        simpa [mem_compl_iff, mem_ball, dist_eq_norm] using hx)
    have hmodel : Ht' t '' closedBall (0 : E4) 1 = closedBall (0 : E4) 1 := by
      apply Set.eq_of_subset_of_subset
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [mem_closedBall, dist_zero_right] at hz ⊢
        by_contra hcon
        rw [not_le] at hcon
        have hfixmem : Ht' t (Ht' t z) = Ht' t z := hfix₁ _ (le_of_lt (lt_trans hb1 hcon))
        have hz_eq : Ht' t z = z := (Ht' t).injective hfixmem
        rw [hz_eq] at hcon
        linarith
      · intro y hy
        rw [mem_closedBall, dist_zero_right] at hy
        refine ⟨(Ht' t).symm y, ?_, (Ht' t).apply_symm_apply y⟩
        rw [mem_closedBall, dist_zero_right]
        by_contra hcon
        rw [not_le] at hcon
        have hfixmem : Ht' t ((Ht' t).symm y) = (Ht' t).symm y :=
          hfix₁ _ (le_of_lt (lt_trans hb1 hcon))
        rw [(Ht' t).apply_symm_apply] at hfixmem
        rw [hfixmem] at hy
        linarith
    have hcomp : ((F t) : E → E) ∘ (c : E4 → E) = (c : E4 → E) ∘ (Ht' t) := by
      funext y
      exact hFapply t y
    have himg : F t '' ((c : E4 → E) '' closedBall (0 : E4) 1)
        = (c : E4 → E) '' (Ht' t '' closedBall (0 : E4) 1) := by
      simp only [← Set.image_comp]
      rw [hcomp]
    rw [himg, hmodel]
  · -- the endpoint shell inclusion
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hxcell, hxnot⟩ := hx
    have hxcell' : x ∈ (c : E4 → E) '' closedBall (0 : E4) 1 := by
      rw [hcball]; exact hxcell
    obtain ⟨z, hz, rfl⟩ := hxcell'
    have hHt1 : Ht' 1 = e.symm := by
      show Hm ((1 : unitInterval) : ℝ) = e.symm
      rw [show ((1 : unitInterval) : ℝ) = (1 : ℝ) from rfl]
      exact h1
    rw [hFapply, hHt1]
    have hznot : ¬ ‖z‖ ≤ ρ := by
      intro h
      apply hxnot
      exact ⟨z, by rwa [mem_closedBall, dist_zero_right], rfl⟩
    have hmaps : MapsTo e (closedBall (0 : E4) a) (ball (0 : E4) ρ) :=
      compression_mapsTo (E := E4) (R := a) (a := a) (hR := rfl) hδ hη (by linarith : (0:ℝ) < b)
        hcc hηdef hccR hδε hρa hηε rfl hηS
    have hgt : a < ‖e.symm z‖ := compression_symm_norm_gt (e := e) (a := a) (ρ := ρ) hmaps (not_le.mp hznot)
    have hle : ‖e.symm z‖ ≤ 1 := by
      rw [mem_closedBall, dist_zero_right] at hz
      by_cases h : ‖z‖ < 1
      · exact le_of_lt (symm_preserves_ball (e := e) (b := b) hb1 hfix_out z h)
      · push_neg at h
        rw [hsymm_fix z (le_trans hb1.le h)]
        exact hz
    exact haV _ hgt.le hle
  · -- the compact support
    refine ⟨(c : E4 → E) '' closedBall (0 : E4) b, ?_, ?_, ?_⟩
    · exact (isCompact_closedBall (0 : E4) b).image hc
    · -- inside the cell interior
      intro u hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [mem_closedBall, dist_zero_right] at hv
      have hvint : v ∈ ball (0 : E4) 1 := by
        rw [mem_ball, dist_zero_right]; linarith
      have hopen : IsOpen ((c : E4 → E) '' ball (0 : E4) 1) := hc_open.isOpenMap _ Metric.isOpen_ball
      have hsub : (c : E4 → E) '' ball (0 : E4) 1 ⊆ (derivedNeighborhoodCell R s).space := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := hw
        rw [← hcball]
        refine ⟨u, ?_, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        exact le_of_lt (by rwa [mem_ball, dist_zero_right] at hu)
      exact interior_maximal hsub hopen ⟨v, hvint, rfl⟩
    · -- fixed outside
      intro t x hx
      exact hFout t x hx
  · -- the common trace neighbourhood
    refine ⟨⟨(c : E4 → E) '' {y : E4 | b < ‖y‖}, ?_⟩, ?_, ?_⟩
    · exact hc_open.isOpenMap _ (isOpen_lt continuous_const continuous_norm)
    · intro u hu
      have hu' : u ∈ (c : E4 → E) '' (sphere (0 : E4) 1) := by
        rw [hcsphere]; exact hu
      obtain ⟨v, hv, rfl⟩ := hu'
      refine ⟨v, ?_, rfl⟩
      have hv1 : ‖v‖ = 1 := by
        rw [mem_sphere, dist_zero_right] at hv
        exact hv
      show b < ‖v‖
      rw [hv1]; exact hb1
    · intro t x hx
      obtain ⟨w, hw, rfl⟩ := hx
      show F t ((c : E4 → E) w) = (c : E4 → E) w
      have hw' : b < ‖w‖ := hw
      rw [hFapply, (hfixall (t : ℝ)).1 (by
        rw [mem_compl_iff, mem_ball, not_lt]
        simpa using le_of_lt hw')]
      rfl

end DS026
