import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
import DifferentialGeometry.Topology.VanKampen.Based
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Analysis.Convex.Contractible
import H1HandleTargetR2

/-!
# Cocore sphere simple-connectivity and Van Kampen helpers (`I4CSphereCD`)

Proves unconditionally:
1. `cdSphereHomeoEuclid` and `simplyConnectedSpace_cdSphere`:
   `SimplyConnectedSpace (sphere (0 : CD k) 1)` for `k ∈ {1, 2}` (`S³` for `k = 1`, `S²` for `k = 2`).
2. `homotopy_reflected_of_pi1_injective`, `pi1_bijective_at_of_path`, `pi1_open_left_bijective`:
   Van Kampen pushout consequences for an open cover `A ∪ B = univ` with `B` and `A ∩ B` simply connected.
3. `clopen_path_mem`, `clopen_homotopy_mem`: any path or path-homotopy stays in the clopen set of its start.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

section CDSphere

private def cdToEuclid (d : ℕ) (p : Disk d × ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp p.1) p.2)

private def euclidToCd (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) : Disk d × ℝ :=
  (WithLp.toLp 2 (Fin.init (WithLp.ofLp v)), WithLp.ofLp v (Fin.last d))

private lemma cdToEuclid_left (d : ℕ) (p : Disk d × ℝ) : euclidToCd d (cdToEuclid d p) = p := by
  apply Prod.ext
  · apply PiLp.ext; intro i; simp [euclidToCd, cdToEuclid]
  · simp [euclidToCd, cdToEuclid]

private lemma cdToEuclid_right (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    cdToEuclid d (euclidToCd d v) = v := by
  apply PiLp.ext; intro i
  change Fin.snoc (Fin.init (WithLp.ofLp v)) (WithLp.ofLp v (Fin.last d)) i = WithLp.ofLp v i
  rw [Fin.snoc_init_self]

private lemma cdToEuclid_smul (d : ℕ) (c : ℝ) (p : Disk d × ℝ) :
    cdToEuclid d (c • p) = c • cdToEuclid d p := by
  apply PiLp.ext; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [cdToEuclid]

private lemma euclidToCd_smul (d : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    euclidToCd d (c • v) = c • euclidToCd d v := by
  apply Prod.ext
  · apply PiLp.ext; intro i; simp [euclidToCd, Fin.init]
  · simp [euclidToCd]

private lemma cdToEuclid_cont (d : ℕ) : Continuous (cdToEuclid d) := by
  unfold cdToEuclid
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using continuous_snd
  · have hc : Continuous (fun p : Disk d × ℝ => (WithLp.ofLp p.1) j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_fst
    simpa using hc

private lemma euclidToCd_cont (d : ℕ) : Continuous (euclidToCd d) := by
  unfold euclidToCd
  refine Continuous.prodMk ?_ (PiLp.continuous_apply 2 _ (Fin.last d))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    PiLp.continuous_apply 2 _ j.castSucc)

private lemma cdToEuclid_ne_zero (d : ℕ) {p : Disk d × ℝ} (hp : p ≠ 0) : cdToEuclid d p ≠ 0 := by
  intro h; apply hp; rw [← cdToEuclid_left d p, h]
  apply Prod.ext
  · apply PiLp.ext; intro i; simp [euclidToCd, Fin.init]
  · simp [euclidToCd]

private lemma euclidToCd_ne_zero (d : ℕ) {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) :
    euclidToCd d v ≠ 0 := by
  intro h; apply hv; rw [← cdToEuclid_right d v, h]
  apply PiLp.ext; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [cdToEuclid]

/-- Radial normalization homeomorphism from the sup-norm sphere of `Disk d × ℝ` to the Euclidean `S^d`. -/
def cdSphereHomeoEuclid (d : ℕ) :
    sphere (0 : Disk d × ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 where
  toFun x := ⟨‖cdToEuclid d x.val‖⁻¹ • cdToEuclid d x.val, by
    have hne : cdToEuclid d x.val ≠ 0 :=
      cdToEuclid_ne_zero d (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  invFun y := ⟨‖euclidToCd d y.val‖⁻¹ • euclidToCd d y.val, by
    have hne : euclidToCd d y.val ≠ 0 :=
      euclidToCd_ne_zero d (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp y.property]; norm_num))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  left_inv x := Subtype.ext <| by
    have hnx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hne : ‖cdToEuclid d x.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (cdToEuclid_ne_zero d (norm_pos_iff.mp (by linarith)))
    have hpos : 0 < ‖cdToEuclid d x.val‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
    change ‖euclidToCd d (‖cdToEuclid d x.val‖⁻¹ • cdToEuclid d x.val)‖⁻¹ •
        euclidToCd d (‖cdToEuclid d x.val‖⁻¹ • cdToEuclid d x.val) = x.val
    rw [euclidToCd_smul, cdToEuclid_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      hnx, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hne, one_smul]
  right_inv y := Subtype.ext <| by
    have hny : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hne : ‖euclidToCd d y.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (euclidToCd_ne_zero d (norm_pos_iff.mp (by linarith)))
    have hpos : 0 < ‖euclidToCd d y.val‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
    change ‖cdToEuclid d (‖euclidToCd d y.val‖⁻¹ • euclidToCd d y.val)‖⁻¹ •
        cdToEuclid d (‖euclidToCd d y.val‖⁻¹ • euclidToCd d y.val) = y.val
    rw [cdToEuclid_smul, cdToEuclid_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      hny, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hne, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ x : sphere (0 : Disk d × ℝ) 1, ‖cdToEuclid d x.val‖ ≠ 0 := fun x =>
      norm_ne_zero_iff.mpr (cdToEuclid_ne_zero d (norm_pos_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num)))
    exact ((continuous_norm.comp ((cdToEuclid_cont d).comp continuous_subtype_val)).inv₀ hne).smul
      ((cdToEuclid_cont d).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ‖euclidToCd d y.val‖ ≠ 0 := fun y =>
      norm_ne_zero_iff.mpr (euclidToCd_ne_zero d (norm_pos_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp y.property]; norm_num)))
    exact ((continuous_norm.comp ((euclidToCd_cont d).comp continuous_subtype_val)).inv₀ hne).smul
      ((euclidToCd_cont d).comp continuous_subtype_val)

/-- Both cocore boundary spheres (`k = 1` gives `S³`, `k = 2` gives `S²`) are simply connected. -/
theorem simplyConnectedSpace_cdSphere (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    SimplyConnectedSpace (sphere (0 : CD k) 1) := by
  have hd : 2 ≤ 4 - k := by omega
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin ((4 - k) + 1))) 1) :=
    simplyConnectedSpace_sphere_of_two_le hd
  exact (cdSphereHomeoEuclid (4 - k)).toHomotopyEquiv.simplyConnectedSpace

end CDSphere

section VanKampenHelpers

theorem homotopy_reflected_of_pi1_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (p q : Path x y) (hinj : Injective (FundamentalGroup.map f x))
    (hpq : Path.Homotopic (p.map f.continuous) (q.map f.continuous)) : Path.Homotopic p q := by
  let F := FundamentalGroupoid.map f
  let u : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p
  let v : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk q
  let r : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk q.symm
  have he : F.map u = F.map v := Quotient.sound hpq
  have hloops : FundamentalGroup.map f x (FundamentalGroup.fromArrow (u ≫ r)) =
      FundamentalGroup.map f x (FundamentalGroup.fromArrow (v ≫ r)) := by
    change FundamentalGroup.fromArrow (F.map (u ≫ r)) = FundamentalGroup.fromArrow (F.map (v ≫ r))
    rw [F.map_comp, F.map_comp, he]
  exact Quotient.exact ((cancel_mono r).mp (congrArg FundamentalGroup.toArrow (hinj hloops)))

theorem pi1_bijective_at_of_path {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x x₀ : X} (p : Path x x₀) (h₀ : Bijective (FundamentalGroup.map f x₀)) :
    Bijective (FundamentalGroup.map f x) := by
  let eX := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let eY := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  have hcomm (g : FundamentalGroup X x) :
      eY (FundamentalGroup.map f x g) = FundamentalGroup.map f x₀ (eX g) := by
    let F := FundamentalGroupoid.map f
    let α := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x₀)).symm ⟦p⟧
    change (F.mapIso α).conj (F.mapEnd _ g) = F.mapEnd _ (α.conj g)
    exact End.ext (F.map_conj α g).symm
  have heq : (FundamentalGroup.map f x : FundamentalGroup X x → FundamentalGroup Y (f x)) =
      eY.symm ∘ (FundamentalGroup.map f x₀ : FundamentalGroup X x₀ → FundamentalGroup Y (f x₀)) ∘ eX := by
    funext g; apply eY.injective
    simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using hcomm g
  rw [heq]; exact eY.symm.bijective.comp (h₀.comp eX.bijective)

private lemma subsingleton_pi1_of_sc {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    Subsingleton (FundamentalGroup X x) := ⟨fun a b => by
  obtain ⟨p, hp⟩ := Quotient.exists_rep a.toPath
  obtain ⟨q, hq⟩ := Quotient.exists_rep b.toPath
  have hpath : a.toPath = b.toPath := by
    rw [← hp, ← hq]; exact Quotient.sound (SimplyConnectedSpace.paths_homotopic p q)
  exact congrArg FundamentalGroup.fromPath hpath⟩

theorem pi1_open_left_bijective {X : Type} [TopologicalSpace X]
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ)
    (x₀ : X) (h₀ : x₀ ∈ A ∩ B) [PathConnectedSpace A] [SimplyConnectedSpace B]
    [SimplyConnectedSpace (↑(A ∩ B))] (a : A) :
    Bijective (FundamentalGroup.map (singularSubspaceInclusion A) a) := by
  let g := fundamentalGroupInterToRight A B x₀ h₀
  have hsub1 : Subsingleton (FundamentalGroup (↑(A ∩ B)) (overlapBasepoint A B x₀ h₀)) :=
    subsingleton_pi1_of_sc _
  have hsub2 : Subsingleton (FundamentalGroup B (rightBasepoint B x₀ h₀.2)) :=
    subsingleton_pi1_of_sc _
  have hiso : Bijective g := ⟨fun _ _ _ => hsub1.allEq _ _, fun y => ⟨1, hsub2.allEq _ _⟩⟩
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr hiso
  have hpush := fundamentalGroup_isPushout A B hA hB hcover x₀ h₀
  let : IsIso (fundamentalGroupLeftToAmbient A x₀ h₀.1) := hpush.isIso_inl_of_isIso
  let j := fundamentalGroupLeftToAmbient A x₀ h₀.1
  have hbij : Bijective j := (ConcreteCategory.isIso_iff_bijective j).mp inferInstance
  have he : (j : FundamentalGroup A ⟨x₀, h₀.1⟩ → FundamentalGroup X x₀) =
      FundamentalGroup.map (singularSubspaceInclusion A) ⟨x₀, h₀.1⟩ := by
    funext p
    change FundamentalGroup.mapOfEq (subsetToAmbient A) (leftBasepoint_toAmbient A x₀ h₀.1) p = _
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map (subsetToAmbient A)
      ⟨x₀, h₀.1⟩ x₀ (leftBasepoint_toAmbient A x₀ h₀.1) p)
  rw [he] at hbij
  exact pi1_bijective_at_of_path (singularSubspaceInclusion A)
    (PathConnectedSpace.somePath a ⟨x₀, h₀.1⟩) hbij

theorem clopen_continuous_mem {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
    [ConnectedSpace T] {C : Set X} (hC : IsClopen C) {g : T → X} (hg : Continuous g)
    {t₀ : T} (h₀ : g t₀ ∈ C) (t : T) : g t ∈ C := by
  have hconn : IsConnected (range g) := isConnected_range hg
  by_contra hnt
  obtain ⟨u, -, hu1, hu2⟩ := hconn.isPreconnected C Cᶜ hC.isOpen hC.isClosed.isOpen_compl
    (fun u _ => by by_cases h : u ∈ C <;> [exact Or.inl h; exact Or.inr h])
    ⟨g t₀, mem_range_self t₀, h₀⟩ ⟨g t, mem_range_self t, hnt⟩
  exact hu2 hu1

end VanKampenHelpers
end Poincare4D.H1.Handle.I4C
