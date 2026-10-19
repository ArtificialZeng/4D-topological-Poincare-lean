import PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension
import DifferentialGeometry.Topology.ClosedCover

/-! A genuine closed-chart-ball filling, pasted to the identity outside its
open ball, constructs a retraction of the whole ambient space. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PunctureCoreRetraction
open Set Metric Topology
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {M : Type v} [TopologicalSpace M] [T2Space M]

def outside (ψ : E→M) : Set M := (ψ '' ball 0 1)ᶜ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [T2Space M] in
theorem sphere_mem_outside (ψ : E→M) (hψ : IsOpenEmbedding ψ) (x : sphere (0:E) 1) :
    ψ x∈outside ψ := by
  rintro ⟨y,hy,he⟩
  have he' : y=(x:E) := hψ.injective he
  have hlt : ‖(x:E)‖<1 := he' ▸ (mem_ball_zero_iff.mp hy)
  exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp x.2).ge) hlt

def sphereInOutside (ψ : E→M) (hψ : IsOpenEmbedding ψ) : C(sphere (0:E) 1,outside ψ) :=
  ⟨fun x=>⟨ψ x,sphere_mem_outside ψ hψ x⟩,
    (hψ.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [Nontrivial E] in
/-- A disk extension is intermediate constructive data, not an input to the
benchmark manifold theorem. -/
theorem exists_retraction_of_disk_extension (ψ : E→M) (hψ : IsOpenEmbedding ψ)
    (F : C(closedBall (0:E) 1,outside ψ))
    (hF : ∀x : sphere (0:E) 1, F ⟨x,sphere_subset_closedBall x.2⟩=sphereInOutside ψ hψ x) :
    ∃r : C(M,outside ψ), ∀x : outside ψ, r x=x := by
  classical
  let φ : closedBall (0:E) 1→M := fun x=>ψ x
  have hφ : IsEmbedding φ := hψ.isEmbedding.comp IsEmbedding.subtypeVal
  let e : closedBall (0:E) 1 ≃ₜ range φ := hφ.toHomeomorph
  let insideMap : C(range φ,outside ψ) := F.comp e.symm
  have hmeet (x : M) (hc : x∈range φ) (hn : x∈outside ψ) :
      insideMap ⟨x,hc⟩=⟨x,hn⟩ := by
    let z : closedBall (0:E) 1 := e.symm ⟨x,hc⟩
    have hz : ψ (z:E)=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hc⟩)
    have hnorm : ‖(z:E)‖=1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp z.2)
      exact le_of_not_gt (fun hlt => hn ⟨z,mem_ball_zero_iff.mpr hlt,hz⟩)
    let a : sphere (0:E) 1 := ⟨z,mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hf := hF a
    apply Subtype.ext
    exact (congrArg Subtype.val hf).trans hz
  let S : Bool→Set M := fun b=>if b then outside ψ else range φ
  let maps : ∀b,C(S b,outside ψ) := fun b=>by
    cases b
    · exact insideMap
    · exact ContinuousMap.id _
  have hcompat (i j : Bool) (x : M) (hi : x∈S i) (hj : x∈S j) :
      maps i ⟨x,hi⟩=maps j ⟨x,hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact hmeet x hi hj
    · exact (hmeet x hj hi).symm
    · rfl
  have hcover : ⋃i,S i=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x∈outside ψ
    · exact mem_iUnion.mpr ⟨true,hx⟩
    · have hxin : x∈ψ '' ball 0 1 := not_not.mp hx
      obtain ⟨z,hz,rfl⟩ := hxin
      exact mem_iUnion.mpr ⟨false,⟨⟨z,ball_subset_closedBall hz⟩,rfl⟩⟩
  have hclosed (i : Bool) : IsClosed (S i) := by
    cases i
    · exact (isCompact_range (hψ.continuous.comp continuous_subtype_val)).isClosed
    · exact (hψ.isOpenMap _ isOpen_ball).isClosed_compl
  let r := ContinuousMap.liftClosedCover S maps hcompat hcover hclosed (locallyFinite_of_finite _)
  refine ⟨r,fun x=>?_⟩
  exact ContinuousMap.liftClosedCover_coe (S:=S) (φ:=maps)
    (hφ:=hcompat) (hcov:=hcover) (hclosed:=hclosed)
    (hfinite:=locallyFinite_of_finite _) (i:=true) x

/-- The filling is obtained from an actual nullhomotopy of the characteristic
sphere. No disk filling or retraction is a premise here. -/
theorem exists_retraction_of_sphere_nullhomotopic (ψ : E→M) (hψ : IsOpenEmbedding ψ)
    (hn : (sphereInOutside ψ hψ).Nullhomotopic) :
    ∃r : C(M,outside ψ), ∀x : outside ψ, r x=x := by
  obtain ⟨F,hF⟩ := Poincare.Topology.exists_disk_extension_of_nullhomotopic
    (sphereInOutside ψ hψ) hn
  exact exists_retraction_of_disk_extension ψ hψ F hF
end Poincare4D.PunctureCoreRetraction
