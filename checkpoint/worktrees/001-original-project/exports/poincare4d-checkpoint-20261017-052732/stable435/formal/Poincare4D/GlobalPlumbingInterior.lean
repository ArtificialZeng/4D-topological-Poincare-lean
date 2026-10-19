import Poincare4D.GlobalPlumbingRetraction
import Poincare4D.GlobalPlumbingCircle

/-!
An intrinsic open interior locus of the actual compact plumbing quotient.
The local predicate retains the glued outer ports with strict normal radius
and excludes the lateral faces, including the concave corner. It agrees
exactly with the outside predicate on both actual attaching ports.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingInterior

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing

def localGood (negative : Bool) : Set (LocalPatch negative) :=
  {p | ‖(KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).1‖ < normalRadius ∨
    ‖(KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius) p).2‖ < normalRadius}

def outsideGood : Set Outside :=
  {p | ‖(p.1 : Plane)‖ < 3 ∧ ‖(p.2 : Plane)‖ < normalRadius}

def interiorSet (negative : Bool) : Set (Space negative) :=
  localInclusion negative '' localGood negative ∪ outsideInclusion negative '' outsideGood

abbrev InteriorSpace (negative : Bool) := interiorSet negative

theorem isOpen_localGood (negative : Bool) : IsOpen (localGood negative) := by
  have hc : Continuous (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
    continuous_subtype_val.comp
      (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).continuous
  exact (isOpen_lt (continuous_fst.comp hc).norm continuous_const).union
    (isOpen_lt (continuous_snd.comp hc).norm continuous_const)

theorem isOpen_outsideGood : IsOpen outsideGood :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)

theorem localGood_port (negative : Bool) (a : Ports) :
    localPorts negative a ∈ localGood negative ↔ ‖(a.2.2 : Plane)‖ < normalRadius := by
  change _ < normalRadius ∨ _ < normalRadius ↔ _
  rw [GlobalPlumbingCore.localPorts_realization]
  rcases a with ⟨b, z, w⟩
  cases b <;>
    simp [KinkyPlumbing.signedSwap_apply, mem_sphere_zero_iff_norm.mp z.2,
      normalRadius, portRadius] <;> norm_num

theorem outsideGood_port (a : Ports) :
    outsidePorts a ∈ outsideGood ↔ ‖(a.2.2 : Plane)‖ < normalRadius := by
  have hn : ‖center a.1 + (a.2.1 : Plane)‖ < 3 := by
    have h := norm_add_le (center a.1) (a.2.1 : Plane)
    rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at h
    norm_num [portRadius] at h
    linarith
  exact and_iff_right hn

theorem localInclusion_mem_iff (negative : Bool) (x : LocalPatch negative) :
    localInclusion negative x ∈ interiorSet negative ↔ x ∈ localGood negative := by
  constructor
  · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · exact (isClosedEmbedding_localInclusion negative).injective he ▸ hy
    · obtain ⟨a, ha, hb⟩ :=
        (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
          x y).mp he.symm
      have hgood : outsidePorts a ∈ outsideGood := by rwa [hb]
      have hlocal := (localGood_port negative a).mpr ((outsideGood_port a).mp hgood)
      rwa [ha] at hlocal
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

theorem outsideInclusion_mem_iff (negative : Bool) (x : Outside) :
    outsideInclusion negative x ∈ interiorSet negative ↔ x ∈ outsideGood := by
  constructor
  · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · obtain ⟨a, ha, hb⟩ :=
        (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
          y x).mp he
      have hgood : localPorts negative a ∈ localGood negative := by rwa [ha]
      have hout := (outsideGood_port a).mpr ((localGood_port negative a).mp hgood)
      rwa [hb] at hout
    · exact (isClosedEmbedding_outsideInclusion negative).injective he ▸ hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

theorem preimage_interiorSet (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' interiorSet negative =
      Sum.inl '' localGood negative ∪ Sum.inr '' outsideGood := by
  ext p
  cases p with
  | inl x =>
    change localInclusion negative x ∈ interiorSet negative ↔ _
    rw [localInclusion_mem_iff]
    simp
  | inr x =>
    change outsideInclusion negative x ∈ interiorSet negative ↔ _
    rw [outsideInclusion_mem_iff]
    simp

/-- Openness is proved in the quotient topology by its full saturated preimage. -/
theorem isOpen_interiorSet (negative : Bool) : IsOpen (interiorSet negative) := by
  rw [← (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage,
    preimage_interiorSet]
  exact (isOpenMap_inl _ (isOpen_localGood negative)).union (isOpenMap_inr _ isOpen_outsideGood)

theorem isOpenEmbedding_interiorInclusion (negative : Bool) :
    IsOpenEmbedding ((↑) : InteriorSpace negative → Space negative) :=
  (isOpen_interiorSet negative).isOpenEmbedding_subtypeVal

theorem homotopy_norm_bounds (C : ℝ) (t : I) (p : KinkyPlumbing.Ambient) :
    ‖(LocalPlumbingRetraction.homotopyAmbient C (t, p)).1‖ ≤ ‖p.1‖ ∧
      ‖(LocalPlumbingRetraction.homotopyAmbient C (t, p)).2‖ ≤ ‖p.2‖ :=
  (LocalPlumbingRetraction.convex_closedTube ‖p.2‖ ‖p.1‖).lineMap_mem
    ⟨le_rfl, le_rfl⟩ (LocalPlumbingRetraction.retraction_mem_tube C ⟨le_rfl, le_rfl⟩) t.2

theorem localHomotopy_realization (negative : Bool) (t : I) (p : LocalPatch negative) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (t, p)) =
    LocalPlumbingRetraction.homotopyAmbient
      (portRadius / (portRadius - normalRadius))
      (t, KinkyPlumbing.closedRealization negative (by norm_num) p) := by
  change ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius))
    (GlobalPlumbingRetraction.localHomotopy negative (t, p)) : KinkyPlumbing.Ambient) = _
  rw [GlobalPlumbingRetraction.localHomotopy, Homeomorph.apply_symm_apply]
  rfl

theorem localHomotopy_mem (negative : Bool) (t : I) (p : LocalPatch negative)
    (hp : p ∈ localGood negative) :
    GlobalPlumbingRetraction.localHomotopy negative (t, p) ∈ localGood negative := by
  change _ < normalRadius ∨ _ < normalRadius
  rw [localHomotopy_realization]
  have h := homotopy_norm_bounds (portRadius / (portRadius - normalRadius)) t
    (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p)
  exact hp.elim (fun hx => Or.inl (h.1.trans_lt hx)) (fun hx => Or.inr (h.2.trans_lt hx))

theorem outsideHomotopy_mem (t : I) (p : Outside) (hp : p ∈ outsideGood) :
    GlobalPlumbingRetraction.outsideHomotopy (t, p) ∈ outsideGood := by
  refine ⟨hp.1, ?_⟩
  change ‖(1 - (t : ℝ)) • (p.2 : Plane)‖ < normalRadius
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := t.2.2; linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by have := t.2.1; linarith)).trans_lt hp.2

theorem homotopy_preserves_interior (negative : Bool) (t : I) (p : Space negative)
    (hp : p ∈ interiorSet negative) :
    GlobalPlumbingRetraction.homotopyFun negative (t, p) ∈ interiorSet negative := by
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [GlobalPlumbingRetraction.homotopyFun_local, localInclusion_mem_iff]
    exact localHomotopy_mem negative t x hx
  · rw [GlobalPlumbingRetraction.homotopyFun_outside, outsideInclusion_mem_iff]
    exact outsideHomotopy_mem t x hx

theorem holePiece_norm_lt_three (b : Bool) (x : GlobalPlumbingCore.holePiece b) :
    ‖(x.1 : Plane)‖ < 3 := by
  have hn := norm_add_le ((x.1 : Plane) - center b) (center b)
  rw [sub_add_cancel, norm_center, ← dist_eq_norm] at hn
  have hx : dist (x.1 : Plane) (center b) ≤ portRadius := x.2
  norm_num [portRadius] at hx
  linarith

theorem localAxis_mem (negative b : Bool) (z : GlobalPlumbingCore.SmallDisk) :
    GlobalPlumbingCore.localAxis negative b z ∈ localGood negative := by
  change _ < normalRadius ∨ _ < normalRadius
  rw [GlobalPlumbingCore.localAxis_realization]
  cases b <;> simp [KinkyPlumbing.signedSwap_apply, normalRadius]

/-- The interior part of the actual global disk is exactly its open disk;
its retained outer boundary is not incorrectly included in the open interior. -/
theorem core_mem_interior_iff (negative : Bool) (x : GlobalPlumbingCore.SourceDisk) :
    GlobalPlumbingCore.core negative x ∈ interiorSet negative ↔ ‖(x : Plane)‖ < 3 := by
  rcases GlobalPlumbingCore.source_cases x with ho | ⟨b, hb⟩
  · rw [GlobalPlumbingCore.core_on_outerPiece negative ⟨x, ho⟩]
    change outsideInclusion negative
      (⟨(x : Plane), ho⟩, GlobalPlumbingCore.normalZero) ∈ interiorSet negative ↔ _
    rw [outsideInclusion_mem_iff]
    change (‖(x : Plane)‖ < 3 ∧ ‖(GlobalPlumbingCore.normalZero : Plane)‖ < normalRadius) ↔ _
    simp [GlobalPlumbingCore.normalZero, normalRadius]
  · rw [GlobalPlumbingCore.core_on_holePiece negative b ⟨x, hb⟩]
    change localInclusion negative
      (GlobalPlumbingCore.localAxis negative b
        (GlobalPlumbingCore.holeCoordinate b ⟨x, hb⟩)) ∈ interiorSet negative ↔ _
    rw [localInclusion_mem_iff]
    exact iff_of_true (localAxis_mem negative b _) (holePiece_norm_lt_three b ⟨x, hb⟩)

def interiorCore (negative : Bool) : Set (InteriorSpace negative) :=
  {p | (p : Space negative) ∈ range (GlobalPlumbingCore.core negative)}

/-- The actual global homotopy restricts to an actual strong deformation of
the open interior onto its actual interior core. -/
def strongDeformationRetractInteriorCore (negative : Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (interiorCore negative) where
  retraction := ⟨fun p => ⟨⟨GlobalPlumbingRetraction.homotopyFun negative (1, p),
      homotopy_preserves_interior negative 1 p p.2⟩, by
        change GlobalPlumbingRetraction.homotopyFun negative (1, p) ∈
          range (GlobalPlumbingCore.core negative)
        rw [GlobalPlumbingCore.range_core]
        exact GlobalPlumbingRetraction.homotopyFun_one_mem_core negative p⟩,
    (((GlobalPlumbingRetraction.homotopyFun_continuous negative).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun := fun p => ⟨GlobalPlumbingRetraction.homotopyFun negative (p.1, p.2),
        homotopy_preserves_interior negative p.1 p.2 p.2.2⟩
      continuous_toFun := ((GlobalPlumbingRetraction.homotopyFun_continuous negative).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := by
        intro p
        apply Subtype.ext
        exact GlobalPlumbingRetraction.homotopyFun_zero negative p
      map_one_left := fun _ => rfl
    }
    prop' := by
      intro t p hp
      obtain ⟨x, hx⟩ := hp
      apply Subtype.ext
      change GlobalPlumbingRetraction.homotopyFun negative (t, p) = (p : Space negative)
      rw [← hx]
      exact GlobalPlumbingRetraction.homotopyFun_actualCore negative t x
  }

def homotopyEquivInteriorCore (negative : Bool) :
    InteriorSpace negative ≃ₕ interiorCore negative :=
  (strongDeformationRetractInteriorCore negative).toHomotopyEquiv

end Poincare4D.GlobalPlumbingInterior
