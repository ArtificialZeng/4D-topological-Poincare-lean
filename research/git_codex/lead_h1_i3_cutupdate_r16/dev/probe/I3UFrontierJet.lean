import DGPLevelWindow
import DGPNativeStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- On a shared frontier germ the two defining differentials have the same
kernel. The scalar-flow retraction works on the physical faces as well. -/
theorem frontier_jet_kernel_eq {X Y : Set (W U)} {N : NeatFrontier U X} {L : NeatFrontier U Y}
    {G : Set (W U)} (hG : IsOpen G) {w : W U} (hw : w ∈ G)
    (hX : w ∈ frontier X)
    (hLevels : ∀ u ∈ G, u ∈ frontier X ↔ u ∈ frontier Y)
    (v : DGP.nativeCoords) :
    (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv nativeModel 𝓘(ℝ) N.ρ w) v = 0 ↔
      (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv nativeModel 𝓘(ℝ) L.ρ w) v = 0 := by
  let I := nativeModel
  let J := (nativeModel).prod 𝓘(ℝ)
  have hn : N.ρ w = N.c := N.frontier_subset hX
  have hl : L.ρ w = L.c := L.frontier_subset ((hLevels w hw).mp hX)
  obtain ⟨O,ε,F,hO,hKO,hε,hF,hF₀,hFρ,hFG⟩ :=
    DGP.compact_native_level_window N (K := {w}) isCompact_singleton
      (fun u hu => (mem_singleton_iff.mp hu).symm ▸ hn) hG
      (singleton_subset_iff.mpr hw)
  have hwO : w ∈ O := hKO (mem_singleton w)
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hFAt : ContMDiffAt J I ∞ F (w,0) :=
    (hF _ ⟨hwO,h0⟩).contMDiffAt ((hO.prod isOpen_Ioo).mem_nhds ⟨hwO,h0⟩)
  let d (u : W U) := N.c - N.ρ u
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := contMDiff_const.sub N.smooth
  have hdw : d w = 0 := by simp [d,hn]
  let q (u : W U) := (u,d u)
  let q₀ (u : W U) := (u,(0:ℝ))
  have hq : ContMDiff I J ∞ q := contMDiff_id.prodMk hd
  have hq₀ : ContMDiff I J ∞ q₀ := contMDiff_id.prodMk contMDiff_const
  have hqAt : q w = (w,0) := Prod.ext rfl hdw
  let R := F ∘ q
  have hRw : R w = w := by change F (q w) = w; rw [hqAt,hF₀ _ hwO]
  have hRAt : ContMDiffAt I I ∞ R w :=
    (hqAt ▸ hFAt : ContMDiffAt J I ∞ F (q w)).comp w hq.contMDiffAt
  have hLocal : ∀ᶠ u in 𝓝 w, q u ∈ O ×ˢ Ioo (-ε) ε :=
    hq.continuous.continuousAt ((hO.prod isOpen_Ioo).mem_nhds (hqAt.symm ▸ ⟨hwO,h0⟩))
  have hcN : (N.ρ ∘ R) =ᶠ[𝓝 w] fun _ : W U => N.c := by
    filter_upwards [hLocal] with u hu
    change N.ρ (F (u,d u)) = N.c
    rw [hFρ u hu.1 (d u) hu.2]
    simp [d]
  have hcL : (L.ρ ∘ R) =ᶠ[𝓝 w] fun _ : W U => L.c := by
    filter_upwards [hLocal,hcN] with u hu he
    have hFn : R u ∈ frontier X := by
      rw [neat_frontier_eq N]
      exact he
    exact L.frontier_subset ((hLevels (R u) (hFG hu)).mp hFn)
  let A : (DGP.nativeCoords × ℝ) →L[ℝ] DGP.nativeCoords := mfderiv J I F (w,0)
  let D : DGP.nativeCoords →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) d w
  let u : DGP.nativeCoords := A (0,1)
  have hIdentity : (F ∘ q₀) =ᶠ[𝓝 w] id := by
    filter_upwards [hO.mem_nhds hwO] with x hx
    exact hF₀ x hx
  have hA0 (ξ : DGP.nativeCoords) : A (ξ,0) = ξ := by
    have hcomp := mfderiv_comp w
      (hFAt.mdifferentiableAt (by simp) : MDifferentiableAt J I F (q₀ w))
      (hq₀.mdifferentiableAt (by simp) (x := w))
    rw [DGP.model_mfderiv_eq_of_eventuallyEq hIdentity,mfderiv_id] at hcomp
    have hq₀d := mfderiv_prodMk (I := I) (mdifferentiableAt_id (x := w))
      (mdifferentiableAt_const : MDifferentiableAt I 𝓘(ℝ) (fun _ : W U => (0:ℝ)) w)
    have he := congrArg (fun T : DGP.nativeCoords →L[ℝ] DGP.nativeCoords => T ξ) hcomp
    change ξ = A (mfderiv I J q₀ w ξ) at he
    rw [show q₀ = (fun x : W U => (id x,(0:ℝ))) from rfl,hq₀d,mfderiv_id,mfderiv_const] at he
    exact he.symm
  have hRjet (ξ : DGP.nativeCoords) : mfderiv I I R w ξ = ξ + D ξ • u := by
    have hcomp := mfderiv_comp w
      ((hqAt ▸ hFAt : ContMDiffAt J I ∞ F (q w)).mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp) (x := w))
    have hcomp' := congrArg (fun T : DGP.nativeCoords →L[ℝ] DGP.nativeCoords => T ξ) hcomp
    change mfderiv I I R w ξ = (mfderiv J I F (q w)) (mfderiv I J q w ξ) at hcomp'
    rw [show q = (fun x : W U => (id x,d x)) from rfl,
      mfderiv_prodMk mdifferentiableAt_id (hd.mdifferentiableAt (by simp)),
      mfderiv_id] at hcomp'
    change _ = (mfderiv J I F (q w)) (ξ,D ξ) at hcomp'
    rw [hqAt] at hcomp'
    refine hcomp'.trans ?_
    change A (ξ,D ξ) = ξ + D ξ • A (0,1)
    rw [show (ξ,D ξ) = (ξ,0) + D ξ • ((0,1) : DGP.nativeCoords × ℝ) by ext <;> simp,
      map_add,map_smul,hA0]
  have hLin {g : W U → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) {a : ℝ}
      (he : (g ∘ R) =ᶠ[𝓝 w] fun _ => a) (ξ : DGP.nativeCoords) :
      (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g w) ξ +
        D ξ * (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g w) u = 0 := by
    have hcomp := mfderiv_comp w (hg.mdifferentiableAt (by simp) (x := R w))
      (hRAt.mdifferentiableAt (by simp))
    rw [DGP.model_mfderiv_eq_of_eventuallyEq he,mfderiv_const] at hcomp
    have hh := congrArg (fun T : DGP.nativeCoords →L[ℝ] ℝ => T ξ) hcomp
    change 0 = (mfderiv I 𝓘(ℝ) g (R w)) (mfderiv I I R w ξ) at hh
    let K : DGP.nativeCoords →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g (R w)
    have hK (x : DGP.nativeCoords) : K x =
        (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g w) x :=
      congrArg (fun y => (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g y) x) hRw
    have he' : K (ξ + D ξ • u) = 0 :=
      (congrArg K (hRjet ξ)).symm.trans hh.symm
    rw [map_add,map_smul,hK ξ,hK u] at he'
    exact he'
  have hNonzero {g : W U → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) {a : ℝ}
      (he : (g ∘ R) =ᶠ[𝓝 w] fun _ => a)
      (hnz : (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g w) ≠ 0) :
      (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) g w) u ≠ 0 := by
    intro hz
    apply hnz
    apply ContinuousLinearMap.ext
    intro ξ
    simpa [hz] using hLin hg he ξ
  have hNu := hNonzero N.smooth hcN (N.regular w hn)
  have hLu := hNonzero L.smooth hcL (L.regular w hl)
  constructor
  · intro hv
    have hDv : D v = 0 := by
      have he := hLin N.smooth hcN v
      rw [hv,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_right hNu
    simpa [hDv] using hLin L.smooth hcL v
  · intro hv
    have hDv : D v = 0 := by
      have he := hLin L.smooth hcL v
      rw [hv,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_right hLu
    simpa [hDv] using hLin N.smooth hcN v

end Poincare4D.H1.Handle.I3U
