import H7SLive

/-! Reversal of the handle-oriented product. The edge and product formulas
are adapted from the independent R16 review, RevH7SCheck.lean. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open Section10Skeleton Section10H6 ProperCobordism
variable {P : Type} [TopologicalSpace P] {U : Opens P}

def flipEdgeEquiv (Z : RelTriad U) : Z.edge ≃ₜ (Z.side ∩ Z.upper : Set (W U)) where
  toFun e :=
    let q := Z.side_chart.symm (e, 1)
    ⟨q.val, q.property, (Z.side_upper q).mpr (by simp [q])⟩
  invFun u := (Z.side_chart ⟨u.val, u.property.1⟩).1
  left_inv e := by simp
  right_inv u := by
    apply Subtype.ext
    have h1 : (Z.side_chart ⟨u.val, u.property.1⟩).2 = 1 :=
      (Z.side_upper ⟨u.val, u.property.1⟩).mp u.property.2
    have hpair : ((Z.side_chart ⟨u.val, u.property.1⟩).1, (1 : unitInterval)) =
        Z.side_chart ⟨u.val, u.property.1⟩ := Prod.ext rfl h1.symm
    change (Z.side_chart.symm ((Z.side_chart ⟨u.val, u.property.1⟩).1, 1)).val = u.val
    rw [hpair, Z.side_chart.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (Z.side_chart.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (Z.side_chart.continuous.comp
      (continuous_subtype_val.subtype_mk _))

def flipTriad (Z : RelTriad U) : RelTriad U where
  carrier := Z.carrier
  lower := Z.upper
  upper := Z.lower
  side := Z.side
  edge := Z.side ∩ Z.upper
  boundary := Z.boundary
  compact := Z.compact
  lower_compact := Z.upper_compact
  upper_compact := Z.lower_compact
  side_compact := Z.side_compact
  lower_in := Z.upper_in
  upper_in := Z.lower_in
  side_in := Z.side_in
  boundary_eq := by
    rw [Z.boundary_eq]
    ac_rfl
  edge_eq := rfl
  side_chart :=
    { toFun := fun x => (flipEdgeEquiv Z (Z.side_chart x).1, unitInterval.symm (Z.side_chart x).2)
      invFun := fun q => Z.side_chart.symm ((flipEdgeEquiv Z).symm q.1, unitInterval.symm q.2)
      left_inv := fun x => by simp
      right_inv := fun q => Prod.ext (by simp) (by simp)
      continuous_toFun :=
        ((flipEdgeEquiv Z).continuous.comp (continuous_fst.comp Z.side_chart.continuous)).prodMk
          (unitInterval.continuous_symm.comp (continuous_snd.comp Z.side_chart.continuous))
      continuous_invFun :=
        Z.side_chart.symm.continuous.comp
          (((flipEdgeEquiv Z).symm.continuous.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)) }
  side_lower := fun x => by
    change x.val ∈ Z.upper ↔ unitInterval.symm (Z.side_chart x).2 = 0
    rw [Z.side_upper x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_one
    · intro h; have := congrArg unitInterval.symm h; simpa using this
  side_upper := fun x => by
    change x.val ∈ Z.lower ↔ unitInterval.symm (Z.side_chart x).2 = 1
    rw [Z.side_lower x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_zero
    · intro h; have := congrArg unitInterval.symm h; simpa using this

theorem triadProduct_lower_iff {Z : RelTriad U} (p : TriadProduct Z) (x : Z.carrier) :
    x.val ∈ Z.lower ↔ (p.e x).2 = 0 := by
  constructor
  · intro hx
    have h := p.lower ⟨x.val, hx⟩
    exact congrArg Prod.snd h
  · intro h0
    let y := (p.e x).1
    have he : p.e x = p.e ⟨y.val, Z.lower_in y.property⟩ := by
      rw [p.lower y]; exact Prod.ext rfl h0
    have hEq := congrArg Subtype.val (p.e.injective he)
    exact hEq ▸ y.property

def flipTopEquiv {Z : RelTriad U} (p : TriadProduct Z) : Z.lower ≃ₜ Z.upper where
  toFun y := ⟨(p.e.symm (y, 1)).val, (p.upper _).mpr (by simp)⟩
  invFun z := (p.e ⟨z.val, Z.upper_in z.property⟩).1
  left_inv y := by simp
  right_inv z := by
    apply Subtype.ext
    have h1 : (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 1 := (p.upper _).mp z.property
    have hpair : ((p.e ⟨z.val, Z.upper_in z.property⟩).1, (1 : unitInterval)) =
        p.e ⟨z.val, Z.upper_in z.property⟩ := Prod.ext rfl h1.symm
    change (p.e.symm ((p.e ⟨z.val, Z.upper_in z.property⟩).1, 1)).val = z.val
    rw [hpair, p.e.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp (p.e.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (p.e.continuous.comp (continuous_subtype_val.subtype_mk _))

def flipProduct {Z : RelTriad U} (p : TriadProduct Z) : TriadProduct (flipTriad Z) where
  e :=
    { toFun := fun x => (flipTopEquiv p (p.e x).1, unitInterval.symm (p.e x).2)
      invFun := fun q => p.e.symm ((flipTopEquiv p).symm q.1, unitInterval.symm q.2)
      left_inv := fun x => by
        simp only [Homeomorph.symm_apply_apply, unitInterval.symm_symm, Prod.eta]
        exact p.e.symm_apply_apply x
      right_inv := fun q => Prod.ext
        (by simp only [Homeomorph.apply_symm_apply]; exact (flipTopEquiv p).apply_symm_apply q.1)
        (by simp)
      continuous_toFun :=
        ((flipTopEquiv p).continuous.comp (continuous_fst.comp p.e.continuous)).prodMk
          (unitInterval.continuous_symm.comp (continuous_snd.comp p.e.continuous))
      continuous_invFun :=
        p.e.symm.continuous.comp
          (((flipTopEquiv p).symm.continuous.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)) }
  lower := fun z => by
    have h1 : (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 1 := (p.upper _).mp z.property
    apply Prod.ext
    · exact (flipTopEquiv p).apply_symm_apply z
    · change unitInterval.symm (p.e ⟨z.val, Z.upper_in z.property⟩).2 = 0
      rw [h1]; exact unitInterval.symm_one
  upper := fun x => by
    change x.val ∈ Z.lower ↔ unitInterval.symm (p.e x).2 = 1
    rw [triadProduct_lower_iff p x]
    constructor
    · intro h; rw [h]; exact unitInterval.symm_zero
    · intro h; have := congrArg unitInterval.symm h; simpa using this
  side := fun x => by
    let xc : Z.carrier := ⟨x.val, Z.side_in x.property⟩
    have hs := p.side x
    apply Prod.ext
    · let q : Z.side := Z.side_chart.symm ((Z.side_chart x).1, 1)
      have hq := p.side q
      have hq1 : (p.e ⟨q.val, Z.side_in q.property⟩).1 = (p.e xc).1 := by
        apply Subtype.ext
        have a := congrArg Prod.fst hq
        have b := congrArg Prod.fst hs
        simp [q] at a
        exact a.trans b.symm
      have hq2 : (p.e ⟨q.val, Z.side_in q.property⟩).2 = 1 := by
        have a := congrArg Prod.snd hq
        simpa [q] using a
      have heq : p.e ⟨q.val, Z.side_in q.property⟩ = ((p.e xc).1, 1) := Prod.ext hq1 hq2
      have hinv := congrArg (fun a => (p.e.symm a).val) heq
      rw [p.e.symm_apply_apply] at hinv
      exact hinv.symm
    · exact congrArg unitInterval.symm (congrArg Prod.snd hs)

def flipCollar {Z : RelTriad U} {F : Set (W U)} (c : FaceCollar Z F) :
    FaceCollar (flipTriad Z) F where
  map := c.map
  embedding := c.embedding
  zero := c.zero
  face_iff := c.face_iff
  open_image := c.open_image

def flipCertificate {Z : RelTriad U} (c : TopCertificate Z) : TopCertificate (flipTriad Z) where
  closed_embedding := c.closed_embedding
  ends_disjoint := c.ends_disjoint.symm
  manifold := c.manifold
  lower_manifold := c.upper_manifold
  upper_manifold := c.lower_manifold
  edge_manifold := by
    intro x
    obtain ⟨e, hx⟩ := c.edge_manifold ((flipEdgeEquiv Z).symm x)
    refine ⟨(flipEdgeEquiv Z).symm.toOpenPartialHomeomorph.trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hx⟩
  lowerCollar := flipCollar c.upperCollar
  upperCollar := flipCollar c.lowerCollar
  sideCollar := flipCollar c.sideCollar
  lower_collar_side := c.upper_collar_side
  upper_collar_side := c.lower_collar_side
  side_collar_lower := c.side_collar_upper
  side_collar_upper := c.side_collar_lower

end Poincare4D.H7S
