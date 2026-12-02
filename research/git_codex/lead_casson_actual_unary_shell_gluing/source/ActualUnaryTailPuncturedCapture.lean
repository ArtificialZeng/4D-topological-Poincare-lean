import ActualUnaryTailShellSets

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel)
open CassonGeometricControl (End)

def signedPuncturedSource (T : LevelTree) (b : End T) (d : ℕ) : Set Parameters :=
  interior (signedTube T b d) \ ⋂ n, signedTube T b n

def signedPuncturedNeighborhood (T : LevelTree) (b : End T) (d : ℕ) (a : Parameters) :
    Set (StandardFrontier T) :=
  signedFrontierNeighborhood T b d \ {Quot.mk (componentRel (standardEnds T)) a}

theorem signedPuncturedNeighborhood_preimage {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ n, a ∈ signedTube T b n) (d : ℕ) :
    Quot.mk (componentRel (standardEnds T)) ⁻¹' signedPuncturedNeighborhood T b d a =
      signedPuncturedSource T b d := by
  simp only [signedPuncturedNeighborhood,signedPuncturedSource,preimage_sdiff,
    preimage_signedFrontierNeighborhood,← standardEnd_fiber_eq ha]
  rfl

theorem signedPuncturedSource_isOpen (T : LevelTree) (b : End T) (d : ℕ) :
    IsOpen (signedPuncturedSource T b d) :=
  isOpen_interior.sdiff (isClosed_iInter fun n => (signedTube_compact T b n).isClosed)

theorem not_standardEnd_of_signedPuncturedSource {T : LevelTree} {b : End T} {d : ℕ}
    (hu : UnarySignedTail T b d) {x : Parameters} (hx : x ∈ signedPuncturedSource T b d) :
    x ∉ standardEnds T := by
  intro he
  apply hx.2
  rw [← standardEnds_inter_signedTube_eq hu]
  exact ⟨he,interior_subset hx.1⟩

private theorem eq_or_both_standardEnds_of_eqv (T : LevelTree) {x y : Parameters}
    (h : Relation.EqvGen (componentRel (standardEnds T)) x y) :
    x = y ∨ (x ∈ standardEnds T ∧ y ∈ standardEnds T) := by
  induction h with
  | refl x => exact Or.inl rfl
  | rel x y h =>
    rcases h with h | ⟨hx,hy,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨hx,hy⟩
  | symm x y _ h =>
    rcases h with rfl | ⟨hx,hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy,hx⟩
  | trans x y z _ _ h₁ h₂ =>
    rcases h₁ with rfl | ⟨hx,hy⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨_,hz⟩
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hx,hz⟩

theorem signedQuot_eq_of_not_standardEnd {T : LevelTree} {x y : Parameters} (hx : x ∉ standardEnds T)
    (h : Quot.mk (componentRel (standardEnds T)) x = Quot.mk (componentRel (standardEnds T)) y) :
    x = y :=
  (eq_or_both_standardEnds_of_eqv T (Quot.eqvGen_exact h)).resolve_right (fun he => hx he.1)

private def puncturedQuotRead {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ n, a ∈ signedTube T b n) (d : ℕ) :
    C(signedPuncturedSource T b d,signedPuncturedNeighborhood T b d a) :=
  ⟨fun x => ⟨Quot.mk (componentRel (standardEnds T)) x.val, by
    change x.val ∈ Quot.mk (componentRel (standardEnds T)) ⁻¹' signedPuncturedNeighborhood T b d a
    rw [signedPuncturedNeighborhood_preimage ha]
    exact x.property⟩,
    (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _⟩

private theorem puncturedQuotRead_bijective {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d) :
    Bijective (puncturedQuotRead ha d) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact signedQuot_eq_of_not_standardEnd (not_standardEnd_of_signedPuncturedSource hu x.property)
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨x,hx⟩ := Quot.exists_rep y.val
    have hmem : x ∈ signedPuncturedSource T b d := by
      rw [← signedPuncturedNeighborhood_preimage ha,mem_preimage,hx]
      exact y.property
    exact ⟨⟨x,hmem⟩,Subtype.ext hx⟩

private theorem preimage_quot_image_off_standardEnds {T : LevelTree} {U : Set Parameters}
    (hU : ∀ x ∈ U, x ∉ standardEnds T) :
    Quot.mk (componentRel (standardEnds T)) ⁻¹' (Quot.mk (componentRel (standardEnds T)) '' U) = U := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← signedQuot_eq_of_not_standardEnd (hU y hy) h]
  · intro hx
    exact ⟨x,hx,rfl⟩

private theorem puncturedQuotRead_open {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d) :
    IsOpenMap (puncturedQuotRead ha d) := by
  intro U hU
  let V : Set Parameters := Subtype.val '' U
  have hV : IsOpen V := (signedPuncturedSource_isOpen T b d).isOpenEmbedding_subtypeVal.isOpenMap U hU
  have hVoff (x : Parameters) (hx : x ∈ V) : x ∉ standardEnds T := by
    obtain ⟨y,_,rfl⟩ := hx
    exact not_standardEnd_of_signedPuncturedSource hu y.property
  have hIm : IsOpen (Quot.mk (componentRel (standardEnds T)) '' V) := by
    apply (isQuotientMap_quot_mk (r := componentRel (standardEnds T))).isCoinducing.isOpen_preimage.mp
    rw [preimage_quot_image_off_standardEnds hVoff]
    exact hV
  have he : (puncturedQuotRead ha d) '' U =
      Subtype.val ⁻¹' (Quot.mk (componentRel (standardEnds T)) '' V) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨x,hx,Subtype.ext he⟩
  rw [he]
  exact hIm.preimage continuous_subtype_val

/-- A punctured unary tail neighborhood has the exact uncollapsed solid
torus model with its whole residual fiber deleted. -/
def signedPuncturedHomeomorph {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d) :
    signedPuncturedSource T b d ≃ₜ signedPuncturedNeighborhood T b d a :=
  (Equiv.ofBijective (puncturedQuotRead ha d) (puncturedQuotRead_bijective ha hu)).toHomeomorphOfContinuousOpen
    (puncturedQuotRead ha d).continuous (puncturedQuotRead_open ha hu)

theorem signedPuncturedHomeomorph_read {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    (x : signedPuncturedSource T b d) :
    (signedPuncturedHomeomorph ha hu x).val = Quot.mk (componentRel (standardEnds T)) x.val := rfl

/-- The entire compact image, including all endpoints and parameters,
lifts into one finite consecutive union of original closed shells. -/
theorem exists_finite_signedShell_lift {T : LevelTree} {b : End T} {a : Parameters} {d : ℕ}
    (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(X,signedPuncturedNeighborhood T b d a)) :
    ∃ e, ∃ G : C(X,signedFiniteShell T b d e),
      ∀ x, Quot.mk (componentRel (standardEnds T)) (G x).val = (F x).val := by
  let g : C(X,signedPuncturedSource T b d) :=
    ⟨fun x => (signedPuncturedHomeomorph ha hu).symm (F x),
      (signedPuncturedHomeomorph ha hu).symm.continuous.comp F.continuous⟩
  let K : Set Parameters := range (fun x => (g x).val)
  have hK : IsCompact K := isCompact_range (continuous_subtype_val.comp g.continuous)
  have hdis : Disjoint K (⋂ n, signedTube T b n) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    exact (g x).property.2 hx
  obtain ⟨n,hn,hd⟩ := exists_deep_signedTube_disjoint_compact hK hdis (d+1)
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hn
  have hdis' : Disjoint K (signedTube T b (d+e+1)) := by
    rw [he,Nat.add_right_comm] at hd
    exact hd
  have hin (x : X) : (g x).val ∈ signedFiniteShell T b d e :=
    ⟨interior_subset (g x).property.1,fun h => disjoint_left.mp hdis' ⟨x,rfl⟩ (interior_subset h)⟩
  refine ⟨e,⟨fun x => ⟨(g x).val,hin x⟩,(continuous_subtype_val.comp g.continuous).subtype_mk _⟩,?_⟩
  intro x
  change Quot.mk (componentRel (standardEnds T)) (g x).val = (F x).val
  rw [← signedPuncturedHomeomorph_read ha hu]
  exact congrArg Subtype.val ((signedPuncturedHomeomorph ha hu).apply_symm_apply (F x))

/-- In particular, a punctured nullhomotopy is captured as one continuous
square in a finite consecutive union of the selected original shells. -/
theorem exists_finite_signedShell_lift_nullhomotopy {T : LevelTree} {b : End T} {a : Parameters}
    {d : ℕ} (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    {x : StandardFrontier T} {γ : Path x x} (H : γ.Homotopy (.refl x))
    (hH : ∀ p, H p ∈ signedPuncturedNeighborhood T b d a) :
    ∃ e, ∃ G : C(unitInterval × unitInterval,signedFiniteShell T b d e),
      ∀ p, Quot.mk (componentRel (standardEnds T)) (G p).val = H p :=
  exists_finite_signedShell_lift ha hu ⟨fun p => ⟨H p,hH p⟩,H.continuous.subtype_mk _⟩

/-- The same square is an actual based homotopy in the finite shell
subtype. All four of its boundary reads are kept by the quotient. -/
theorem exists_based_homotopy_in_finite_signedShell {T : LevelTree} {b : End T} {a : Parameters}
    {d : ℕ} (ha : ∀ n, a ∈ signedTube T b n) (hu : UnarySignedTail T b d)
    {x : StandardFrontier T} {γ : Path x x} (H : γ.Homotopy (.refl x))
    (hH : ∀ p, H p ∈ signedPuncturedNeighborhood T b d a) :
    ∃ (e : ℕ) (z : signedFiniteShell T b d e) (p : Path z z)
      (J : p.Homotopy (.refl z)),
      (∀ t, Quot.mk (componentRel (standardEnds T)) (p t).val = γ t) ∧
      (∀ t, Quot.mk (componentRel (standardEnds T)) (J t).val = H t) := by
  obtain ⟨e,G,hG⟩ := exists_finite_signedShell_lift_nullhomotopy ha hu H hH
  let z := G (0,0)
  have hNonend (p : unitInterval × unitInterval) : (G p).val ∉ standardEnds T := by
    apply not_standardEnd_of_signedPuncturedSource hu
    rw [← signedPuncturedNeighborhood_preimage ha,mem_preimage,hG]
    exact hH p
  have hz : Quot.mk (componentRel (standardEnds T)) z.val = x := by
    change Quot.mk (componentRel (standardEnds T)) (G (0,0)).val = x
    rw [hG]
    exact (H.apply_zero 0).trans γ.source
  have same (t : unitInterval × unitInterval) (ht : H t = x) : G t = z := by
    apply Subtype.ext
    apply signedQuot_eq_of_not_standardEnd (hNonend t)
    exact (hG t).trans (ht.trans hz.symm)
  let p : Path z z :=
    { toFun := fun t => G (0,t)
      continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := same (0,1) ((H.apply_zero 1).trans γ.target) }
  let J : p.Homotopy (.refl z) :=
    { toContinuousMap := G
      map_zero_left := fun _ => rfl
      map_one_left := fun t => same (1,t) (H.apply_one t)
      prop' := fun s t ht => by
        have htγ : γ t = x := by
          rcases ht with h0 | h1
          · exact (congrArg γ h0).trans γ.source
          · have h : t = 1 := h1
            exact (congrArg γ h).trans γ.target
        exact (same (s,t) ((H.eq_fst s ht).trans htγ)).trans
          (same (0,t) ((H.apply_zero t).trans htγ)).symm }
  exact ⟨e,z,p,J,fun t => (hG (0,t)).trans (H.apply_zero t),hG⟩

end Poincare4D.ActualFrontier
