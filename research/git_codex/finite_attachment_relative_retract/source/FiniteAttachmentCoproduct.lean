import FiniteAttachmentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteAttachmentRelativeRetract
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy

universe u v w x
variable {κ : Type u} {A : κ → Type v} {B : κ → Type w} {X : Type x}
variable [∀ j, TopologicalSpace (A j)] [∀ j, TopologicalSpace (B j)]
variable [TopologicalSpace X]

def totalCore (K : ∀ j, Set (B j)) : Set (Σ j, B j) := {b | b.2 ∈ K b.1}

theorem totalInclusion_injective (i : ∀ j, C(A j, B j))
    (hi : ∀ j, Injective (i j)) : Injective (totalInclusion i) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have hjk : j = k := congrArg Sigma.fst h
  subst k
  have hab : i j a = i j b := sigma_mk_injective h
  exact congrArg (Sigma.mk j) (hi j hab)

theorem totalAttaching_injective (f : ∀ j, C(A j, X))
    (hf : ∀ j, Injective (f j))
    (hdisj : Pairwise (fun j k => Disjoint (range (f j)) (range (f k)))) :
    Injective (totalAttaching f) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  have hjk : j = k := by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne)) (mem_range_self a) ⟨b,h.symm⟩
  subst k
  exact congrArg (Sigma.mk j) (hf j h)

theorem mem_totalInclusion_range (i : ∀ j, C(A j, B j)) (j : κ) (b : B j) :
    (⟨j,b⟩ : Σ j, B j) ∈ range (totalInclusion i) ↔ b ∈ range (i j) := by
  constructor
  · rintro ⟨⟨k,a⟩,ha⟩
    have hkj : k = j := congrArg Sigma.fst ha
    subst k
    exact ⟨a,sigma_mk_injective ha⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨j,a⟩,rfl⟩

theorem isClosed_totalCore (K : ∀ j, Set (B j)) (hK : ∀ j, IsClosed (K j)) :
    IsClosed (totalCore K) := by
  exact isClosed_sigma_iff.mpr hK

variable (i : ∀ j, C(A j, B j)) (K : ∀ j, Set (B j))
variable (D : ∀ j, StrongDeformationRetract (K j ∪ range (i j)))

def totalChildRetraction : C((Σ j, B j), ↥(totalCore K ∪ range (totalInclusion i))) :=
  ⟨fun b => ⟨⟨b.1,(D b.1).retraction b.2⟩, by
    rcases ((D b.1).retraction b.2).property with hK | hr
    · exact Or.inl hK
    · exact Or.inr ((mem_totalInclusion_range i b.1 _).mpr hr)⟩,
    by
      apply Continuous.subtype_mk
      apply continuous_sigma
      intro j
      exact continuous_sigmaMk.comp
        (continuous_subtype_val.comp (D j).retraction.continuous)⟩

def totalChildMotion (p : I × (Σ j, B j)) : Σ j, B j :=
  ⟨p.2.1,(D p.2.1).homotopy (p.1,p.2.2)⟩

theorem continuous_totalChildMotion : Continuous (totalChildMotion i K D) := by
  let e : (I × (Σ j, B j)) ≃ₜ (Σ j, B j × I) :=
    (Homeomorph.prodComm I (Σ j, B j)).trans Homeomorph.sigmaProdDistrib
  let g : (Σ j, B j × I) → (Σ j, B j) :=
    fun p => ⟨p.1,(D p.1).homotopy (p.2.2,p.2.1)⟩
  have hg : Continuous g := continuous_sigma fun j =>
    continuous_sigmaMk.comp ((D j).homotopy.continuous.comp
      (continuous_snd.prodMk continuous_fst))
  have heq : totalChildMotion i K D = g ∘ e := by
    funext p
    rcases p with ⟨t,j,b⟩
    rfl
  rw [heq]
  exact hg.comp e.continuous

def totalChildRetract : StrongDeformationRetract (totalCore K ∪ range (totalInclusion i)) where
  retraction := totalChildRetraction i K D
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨totalChildMotion i K D,continuous_totalChildMotion i K D⟩
      map_zero_left := by
        rintro ⟨j,b⟩
        change (⟨j,(D j).homotopy (0,b)⟩ : Σ j, B j) = ⟨j,b⟩
        rw [(D j).homotopy.apply_zero]
        rfl
      map_one_left := by
        rintro ⟨j,b⟩
        change (⟨j,(D j).homotopy (1,b)⟩ : Σ j, B j) = ⟨j,(D j).retraction b⟩
        rw [(D j).homotopy.apply_one]
        rfl }
    prop' := by
      rintro t ⟨j,b⟩ hb
      have hb' : b ∈ K j ∪ range (i j) := by
        rcases hb with hK | hr
        · exact Or.inl hK
        · exact Or.inr ((mem_totalInclusion_range i j b).mp hr)
      change (⟨j,(D j).homotopy (t,b)⟩ : Σ j, B j) = ⟨j,b⟩
      rw [(D j).homotopy_fixed_on t hb'] }

@[simp] theorem totalChildRetract_motion (t : I) (j : κ) (b : B j) :
    (totalChildRetract i K D).homotopy (t,⟨j,b⟩) = ⟨j,(D j).homotopy (t,b)⟩ := rfl

end Poincare4D.FiniteAttachmentRelativeRetract
