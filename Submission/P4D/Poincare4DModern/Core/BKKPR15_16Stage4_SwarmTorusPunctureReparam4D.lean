import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStraighten4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Interior reparametrization of the closing puncture

The v4 geometric fields describing the puncture concern its image, its
open interior and its boundary collar. An interior parameter change
preserves this geometry without fixing the complete parameterized
framing. This module makes that distinction explicit.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

structure SwarmInteriorPunctureParam where
  ψ : SmoothEucDiffeo 2
  fix : ∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ψ.toEquiv u = u

namespace SwarmInteriorPunctureParam
variable (a : SwarmInteriorPunctureParam)

theorem fix_inv (u : Euc 2) (hu : 1 / 2 ≤ ‖u‖) : a.ψ.toEquiv.symm u = u := by
  apply a.ψ.toEquiv.injective
  rw [Equiv.apply_symm_apply, a.fix u hu]

theorem mapsTo_closed : MapsTo a.ψ.toEquiv ClosedD2 ClosedD2 := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix_inv (a.ψ.toEquiv u) (by linarith)
  rw [a.ψ.toEquiv.symm_apply_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_inv_closed : MapsTo a.ψ.toEquiv.symm ClosedD2 ClosedD2 := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix (a.ψ.toEquiv.symm u) (by linarith)
  rw [a.ψ.toEquiv.apply_symm_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_open : MapsTo a.ψ.toEquiv OpenD2 OpenD2 := by
  intro u hu
  rw [mem_ball_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix_inv (a.ψ.toEquiv u) (by linarith)
  rw [a.ψ.toEquiv.symm_apply_apply] at h
  rw [← h] at hh
  linarith

theorem mapsTo_inv_open : MapsTo a.ψ.toEquiv.symm OpenD2 OpenD2 := by
  intro u hu
  rw [mem_ball_zero_iff] at hu ⊢
  by_contra! hh
  have h := a.fix (a.ψ.toEquiv.symm u) (by linarith)
  rw [a.ψ.toEquiv.apply_symm_apply] at h
  rw [← h] at hh
  linarith

def discEquiv : ClosedD2 ≃ ClosedD2 where
  toFun u := ⟨a.ψ.toEquiv u.1, a.mapsTo_closed u.2⟩
  invFun u := ⟨a.ψ.toEquiv.symm u.1, a.mapsTo_inv_closed u.2⟩
  left_inv u := Subtype.ext (a.ψ.toEquiv.symm_apply_apply u.1)
  right_inv u := Subtype.ext (a.ψ.toEquiv.apply_symm_apply u.1)

theorem continuous_discEquiv : Continuous a.discEquiv :=
  (a.ψ.contDiff_toFun.continuous.comp continuous_subtype_val).subtype_mk _

theorem discEquiv_fix (u : ClosedD2) (hu : 1 / 2 ≤ ‖(u : Euc 2)‖) :
    a.discEquiv u = u := Subtype.ext (a.fix u.1 hu)

def handleEquiv : StandardHandle ≃ StandardHandle :=
  Equiv.prodCongr a.discEquiv (Equiv.refl _)

theorem continuous_handleEquiv : Continuous a.handleEquiv :=
  (a.continuous_discEquiv.comp continuous_fst).prodMk continuous_snd

theorem handleEquiv_fix_boundary (p : attachingRegion) : a.handleEquiv p.1 = p.1 := by
  exact Prod.ext (a.discEquiv_fix p.1.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)) rfl

def baseLift : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (a.ψ.toEquiv (euc4FstCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (a.ψ.toEquiv.symm (euc4FstCLM z), euc4SndCLM z)
      left_inv z := by
        change euc2ProdToEuc4
          (a.ψ.toEquiv.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, a.ψ.toEquiv.symm_apply_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv z := by
        change euc2ProdToEuc4
          (a.ψ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, a.ψ.toEquiv.apply_symm_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((a.ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((a.ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

theorem baseLift_apply (u v : Euc 2) :
    a.baseLift.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (a.ψ.toEquiv u,v) := by
  change euc2ProdToEuc4 (a.ψ.toEquiv (euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

theorem baseLift_handle (p : StandardHandle) :
    a.baseLift.toEquiv (handleToEuc4 p) = handleToEuc4 (a.handleEquiv p) := by
  exact a.baseLift_apply p.1.1 p.2.1

theorem baseLift_fix (u v : Euc 2) (hu : 1 / 2 ≤ ‖u‖) :
    a.baseLift.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
  rw [a.baseLift_apply, a.fix u hu]

/-- A nontrivial change of parameters supported strictly inside the
central half of the puncture exists. -/
theorem exists_nontrivial : ∃ a : SwarmInteriorPunctureParam, a.ψ.toEquiv 0 ≠ 0 := by
  let u : Fin 1 → Euc 2 := fun _ => (1 / 4 : ℝ) • euc2E0
  let v : Fin 1 → Euc 2 := fun _ => 0
  let d : Fin 1 → ℝ := fun _ => 1/8
  have hn : ‖euc2E0‖ = 1 := by
    have hsq : ‖euc2E0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [euc2E0, Real.norm_eq_abs]
    nlinarith [norm_nonneg euc2E0]
  have hu : ∀ j, ‖u j‖ + d j < 1 - (1/2 : ℝ) := fun _ => by
    dsimp [u,d]; rw [norm_smul,hn,Real.norm_eq_abs]; norm_num
  have hv : ∀ j, ‖v j‖ + d j < 1 - (1/2 : ℝ) := fun _ => by simp [v,d]; norm_num
  have hgap (w : Fin 1 → Euc 2) : Pairwise (fun i j => d i + d j < ‖w i - w j‖) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  obtain ⟨φ,hfix,hmove⟩ := exists_2d_disc_moving_diffeo (η := 1/2) (by norm_num) (by norm_num)
    u v d d (fun _ => by norm_num [d]) (fun _ => by norm_num [d]) hu hv (hgap u) (hgap v)
  let s := swarmNormalScale2D 2 (by norm_num)
  let ψ := (s.trans φ).trans s.symm
  have ψ_eq (z : Euc 2) : ψ.toEquiv z = (2 : ℝ)⁻¹ • φ.toEquiv ((2 : ℝ) • z) := rfl
  refine ⟨⟨ψ,fun z hz => ?_⟩,?_⟩
  · rw [ψ_eq, hfix ((2 : ℝ) • z) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith),
      smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
  · change ψ.toEquiv 0 ≠ 0
    have hm := hmove 0 0 (by simp)
    have hh : φ.toEquiv 0 = u 0 := by simpa [v] using hm
    rw [ψ_eq,smul_zero,hh]
    intro h
    have h0 := congrArg (fun x : Euc 2 => x 0) h
    norm_num [u,euc2E0] at h0

end SwarmInteriorPunctureParam

section Cap
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- An interior change of the base parameter keeps exactly the original
framed boundary, and moves neither the cap image nor its seam. -/
def SmoothCap4D.swarmReparamPuncture (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam) :
    SmoothCap4D b where
  disc :=
    { framing := C.disc.framing.comp ⟨a.handleEquiv,a.continuous_handleEquiv⟩
      agrees_boundary := fun p => by
        change C.disc.framing (a.handleEquiv p.1) = b.map p
        rw [a.handleEquiv_fix_boundary p]; exact C.disc.agrees_boundary p
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨_,rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U,hU,hUinj⟩ := C.disc.locally_injective (a.handleEquiv p)
        exact ⟨a.handleEquiv ⁻¹' U, a.continuous_handleEquiv.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy heq => a.handleEquiv.injective (hUinj hx hy heq)⟩
      extMap := C.disc.extMap ∘ a.baseLift.toEquiv
      contMDiff_extMap := C.disc.contMDiff_extMap.comp a.baseLift.contDiff_toFun.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (a.baseLift.toEquiv (handleToEuc4 p)) = C.disc.framing (a.handleEquiv p)
        rw [a.baseLift_handle]; exact C.disc.extMap_eq _ }
  bij_fderiv := fun p => by
    let z := handleToEuc4 p
    let w := handleToEuc4 (a.handleEquiv p)
    have hw : a.baseLift.toEquiv z = w := a.baseLift_handle p
    have hd : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) w := by
      have h := (contMDiffAt_iff.mp (C.disc.contMDiff_extMap w)).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (h.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (C.disc.extMap (a.baseLift.toEquiv z)) ∘ C.disc.extMap) ∘ a.baseLift.toEquiv) z)
    rw [hw, fderiv_comp z (by rwa [hw]) (a.baseLift.contDiff_toFun.differentiable (by simp) z), hw]
    exact (C.bij_fderiv (a.handleEquiv p)).comp (a.baseLift.bijective_fderiv z)
  open_disj_bdy := C.open_disj_bdy.mono_left (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨a.handleEquiv p, a.mapsTo_open hp, rfl⟩)

theorem SmoothCap4D.swarmReparamPuncture_range (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam) :
    Set.range (C.swarmReparamPuncture a).disc.framing = Set.range C.disc.framing := by
  ext x; constructor
  · rintro ⟨p,rfl⟩; exact ⟨a.handleEquiv p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨a.handleEquiv.symm p, by change C.disc.framing (a.handleEquiv (a.handleEquiv.symm p)) = _; rw [Equiv.apply_symm_apply]⟩

theorem SmoothCap4D.swarmReparamPuncture_core_eq (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam)
    (u : ClosedD2) :
    (C.swarmReparamPuncture a).disc.core u = C.disc.core (a.discEquiv u) := rfl

theorem SmoothCap4D.swarmReparamPuncture_core_range (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam) :
    Set.range (C.swarmReparamPuncture a).disc.core = Set.range C.disc.core := by
  ext x; constructor
  · rintro ⟨u,rfl⟩; exact ⟨a.discEquiv u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨a.discEquiv.symm u, by rw [C.swarmReparamPuncture_core_eq, Equiv.apply_symm_apply]⟩

theorem SmoothCap4D.swarmReparamPuncture_core_open (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam) :
    (C.swarmReparamPuncture a).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} =
      C.disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} := by
  ext x; constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨a.discEquiv u, mem_ball_zero_iff.mp (a.mapsTo_open (mem_ball_zero_iff.mpr hu)),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨a.discEquiv.symm u, mem_ball_zero_iff.mp (a.mapsTo_inv_open (mem_ball_zero_iff.mpr hu)),
      by rw [C.swarmReparamPuncture_core_eq, Equiv.apply_symm_apply]⟩

theorem SmoothCap4D.swarmReparamPuncture_inj (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam)
    (hC : Function.Injective C.disc.framing) :
    Function.Injective (C.swarmReparamPuncture a).disc.framing :=
  hC.comp a.handleEquiv.injective

theorem SmoothCap4D.swarmReparamPuncture_embedding (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam)
    (hC : IsEmbedding C.disc.core) :
    IsEmbedding (C.swarmReparamPuncture a).disc.core := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact hC.comp (a.continuous_discEquiv.isClosedEmbedding a.discEquiv.injective).isEmbedding

theorem SmoothCap4D.swarmReparamPuncture_open_sub (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam) :
    (C.swarmReparamPuncture a).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨a.handleEquiv p, a.mapsTo_open hp, rfl⟩

theorem SmoothCap4D.swarmReparamPuncture_collar (C : SmoothCap4D b) (a : SwarmInteriorPunctureParam)
    (u v : Euc 2) (hu : 1 / 2 ≤ ‖u‖) :
    (C.swarmReparamPuncture a).disc.extMap (euc2ProdToEuc4 (u,v)) =
      C.disc.extMap (euc2ProdToEuc4 (u,v)) := by
  change C.disc.extMap (a.baseLift.toEquiv (euc2ProdToEuc4 (u,v))) = _
  rw [a.baseLift_fix u v hu]

end Cap

section Model
variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K Obs : Set M}
  {C : SmoothChart4D M K} {hKObs : K ⊆ Obs}

/-- The abstract lifted Clifford packet is invariant under interior
reparametrization of its puncture, including its exact collar field.
No change is made to the body, the meridian discs, or the ambient chart. -/
def SwarmLiftedCliffordModel.swarmReparamPuncture
    (L : SwarmLiftedCliffordModel C hKObs) (a : SwarmInteriorPunctureParam) :
    SwarmLiftedCliffordModel C hKObs where
  b_Sigma := L.b_Sigma
  model := L.model
  genus_one := L.genus_one
  meridianA := L.meridianA
  meridianB := L.meridianB
  body_in_tubNhd := L.body_in_tubNhd
  body_in_ball2 := L.body_in_ball2
  meridianA_in_ball2 := L.meridianA_in_ball2
  meridianB_in_ball2 := L.meridianB_in_ball2
  meridianA_core_eq := L.meridianA_core_eq
  meridianB_core_eq := L.meridianB_core_eq
  meridians_disjoint := L.meridians_disjoint
  meridianA_disjoint_whitney := L.meridianA_disjoint_whitney
  meridianB_disjoint_whitney := L.meridianB_disjoint_whitney
  body_core_inter_whitney := L.body_core_inter_whitney
  punctureCap := L.punctureCap.swarmReparamPuncture a
  puncture_inj := L.punctureCap.swarmReparamPuncture_inj a L.puncture_inj
  puncture_open_disj_body := L.puncture_open_disj_body.mono_left
    (L.punctureCap.swarmReparamPuncture_open_sub a)
  puncture_seam_smooth := fun u v hu hv hw => by
    rw [L.punctureCap.swarmReparamPuncture_collar a u v hu.le]
    exact L.puncture_seam_smooth u v hu hv hw
  puncture_core_embedding := L.punctureCap.swarmReparamPuncture_embedding a L.puncture_core_embedding
  puncture_core_in_torus := by
    rw [L.punctureCap.swarmReparamPuncture_core_range a]
    exact L.puncture_core_in_torus
  body_eq := by rw [L.punctureCap.swarmReparamPuncture_core_open a]; exact L.body_eq
  puncture_avoids_basisA := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.puncture_avoids_basisA
  puncture_avoids_basisB := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.puncture_avoids_basisB
  puncture_in_tubNhd := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.puncture_in_tubNhd
  puncture_in_ball2 := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.puncture_in_ball2
  meridianA_disjoint_puncture := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.meridianA_disjoint_puncture
  meridianB_disjoint_puncture := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.meridianB_disjoint_puncture
  puncture_disjoint_whitney := by rw [L.punctureCap.swarmReparamPuncture_range a]; exact L.puncture_disjoint_whitney

/-- The abstract lifted model is not uniquely parameterized: one can
change its puncture framing at the central zero point while keeping
the whole range and all model fields. -/
theorem SwarmLiftedCliffordModel.swarm_exists_different_puncture
    (L : SwarmLiftedCliffordModel C hKObs) :
    ∃ L' : SwarmLiftedCliffordModel C hKObs,
      L'.b_Sigma = L.b_Sigma ∧
      Set.range L'.punctureCap.disc.framing = Set.range L.punctureCap.disc.framing ∧
      L'.punctureCap.disc.framing ≠ L.punctureCap.disc.framing := by
  obtain ⟨a,ha⟩ := SwarmInteriorPunctureParam.exists_nontrivial
  refine ⟨L.swarmReparamPuncture a, rfl, L.punctureCap.swarmReparamPuncture_range a, ?_⟩
  intro heq
  let z : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz := L.puncture_inj (congrFun (congrArg DFunLike.coe heq) (z,z))
  exact ha (congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hz)

end Model

#print axioms SwarmInteriorPunctureParam.exists_nontrivial
#print axioms SwarmLiftedCliffordModel.swarmReparamPuncture
#print axioms SwarmLiftedCliffordModel.swarm_exists_different_puncture
#print axioms SmoothCap4D.swarmReparamPuncture
#print axioms SmoothCap4D.swarmReparamPuncture_range
#print axioms SmoothCap4D.swarmReparamPuncture_core_range
#print axioms SmoothCap4D.swarmReparamPuncture_core_open
#print axioms SmoothCap4D.swarmReparamPuncture_inj
#print axioms SmoothCap4D.swarmReparamPuncture_embedding
#print axioms SmoothCap4D.swarmReparamPuncture_open_sub
#print axioms SmoothCap4D.swarmReparamPuncture_collar

end Poincare4DModern.Core
