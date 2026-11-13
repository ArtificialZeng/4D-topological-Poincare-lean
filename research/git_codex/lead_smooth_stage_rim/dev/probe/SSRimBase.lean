import SSRimCompat
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.SSRimBase
open SmoothStageLead SSRimCharts SSRimCompat
open InteriorHalfSpace (E4)
open SSLeafCrossing
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

/-- At a rim-source point outside the seams, the parent or an angular child piece suffices.
There is no positive-depth axis case because the rim-source normal is nonzero. -/
theorem rim_off_seam_pieces (C : SeamCollar B s) {τ θ : ℝ} {q : Ambient}
    (hq : q ∈ rimSrc C τ θ) (hoff : C.Γ q ∉ seamLocus T m) :
    q ∈ parentPiece s.delta C.ε ∨ q ∈ childPiece s.delta C.ε q.2.arg := by
  by_cases hp : q.1.im < 0 ∨ s.delta < ‖q.2‖
  · exact Or.inl ⟨hq.1.1, hp⟩
  · have hi : 0 < q.1.im := by
      by_contra hn
      have hi0 : q.1.im = 0 := le_antisymm (not_lt.mp hn) (not_lt.mp (fun h => hp (Or.inl h)))
      have hz : ‖q.2‖ ≤ s.delta := not_lt.mp (fun h => hp (Or.inr h))
      obtain ⟨a, _, _, ha⟩ := C.seam q hq.1.1 hi0 hz
      apply hoff
      exact mem_iUnion.mpr ⟨s, a, ha.symm⟩
    exact Or.inr ⟨hq.1.1, hi, SSLeafFields.rotate_mem_slitPlane (rimSrc_normal_ne_zero C hq)⟩

/-- S5 reduction for rim charts only. The two piece-compatibility premises remain explicit. -/
theorem rim_base_of_piece_compat (C : SeamCollar B s) (τ θ : ℝ)
    (hp : ∀ υ, Compat (rimChart C τ θ) (C.parentChart υ))
    (hc : ∀ υ φ, Compat (rimChart C τ θ) (C.childChart υ φ)) :
    ∀ j, Compat (rimChart C τ θ) (B.chart j) := by
  intro j
  apply compat_of_local
  intro y hy
  have hxE : (rimChart C τ θ).symm y ∈ (rimChart C τ θ).source :=
    (rimChart C τ θ).symm.map_source hy.1
  have hxB : (rimChart C τ θ).symm y ∈ (B.chart j).source := hy.2
  rw [rimChart_source] at hxE
  obtain ⟨q, hq, hx⟩ := hxE
  have hoff : C.Γ q ∉ seamLocus T m := by
    intro hs
    exact Set.disjoint_left.mp (B.off_seams j) (hx ▸ hxB) hs
  have hw : q ∈ phaseWindow q.1.re := by simp [phaseWindow]
  rcases rim_off_seam_pieces C hq hoff with hparent | hchild
  · refine ⟨C.parentChart q.1.re, ?_, hp _, C.parentChart_base _ j⟩
    rw [← hx, C.parentChart_source]
    exact ⟨q, ⟨hparent, hw⟩, rfl⟩
  · refine ⟨C.childChart q.1.re q.2.arg, ?_, hc _ _, C.childChart_base _ _ j⟩
    rw [← hx, C.childChart_source]
    exact ⟨q, ⟨hchild, hw⟩, rfl⟩


structure ModelData (C : SeamCollar B s) (τ : ℝ) (e : OpenPartialHomeomorph (Stage T m) H4) where
  src : Set Ambient
  model : src ⊆ seamModel s.delta C.ε ∩ phaseWindow τ
  source : e.source = C.Γ '' src
  val : Ambient → E4
  inv : E4 → Ambient
  apply_val : ∀ q ∈ src, (e (C.Γ q)).val = val q
  inv_val : ∀ q ∈ src, inv (val q) = q

theorem phaseShift_cancel (n : ℤ) (q : Ambient) : phaseShift (-n) (phaseShift n q) = q := by
  simp [phaseShift]

theorem model_compat (C : SeamCollar B s) {τ υ : ℝ}
    {e f : OpenPartialHomeomorph (Stage T m) H4} (A : ModelData C τ e) (D : ModelData C υ f)
    (hA : ∀ a ∈ A.src, ∀ b ∈ D.src, C.Γ a = C.Γ b →
      ContDiffAt ℝ ∞ A.val a ∧ ContDiffAt ℝ ∞ A.inv (A.val a))
    (hD : ∀ a ∈ A.src, ∀ b ∈ D.src, C.Γ a = C.Γ b →
      ContDiffAt ℝ ∞ D.val b ∧ ContDiffAt ℝ ∞ D.inv (D.val b)) : Compat e f := by
  classical
  by_cases ho : ∃ (p : A.src) (q : D.src), C.Γ p = C.Γ q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p (A.model p.property).1 q (D.model q.property).1 hpq
    have hshift : ∀ {a b : Ambient}, a ∈ A.src → b ∈ D.src → C.Γ a = C.Γ b → b = phaseShift n a := by
      intro a b ha hb hab
      obtain ⟨hz, hi, k, hk⟩ := C.inj a (A.model ha).1 b (D.model hb).1 hab
      have he : n = k := phase_integer_unique (A.model p.property).2 (D.model q.property).2
        (A.model ha).2 (D.model hb).2 hn hk
      subst k
      apply Prod.ext
      · apply Complex.ext
        · simpa [phaseShift] using hk
        · simpa [phaseShift] using hi
      · exact hz
    apply compat_of_extensions_at e f (fun y => D.val (phaseShift n (A.inv y)))
      (fun y => A.val (phaseShift (-n) (D.inv y)))
    · intro x hx hy
      rw [A.source] at hx
      rw [D.source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      rw [A.apply_val a ha]
      have ht := (contDiff_phaseShift n).contDiffAt.comp (A.val a) (hA a ha b hb hba.symm).2
      have hf : ContDiffAt ℝ ∞ D.val (phaseShift n (A.inv (A.val a))) := by
        rw [A.inv_val a ha, ← hshift ha hb hba.symm]
        exact (hD a ha b hb hba.symm).1
      exact hf.comp (A.val a) (f := fun y => phaseShift n (A.inv y)) ht
    · intro x hx hy
      rw [D.source] at hx
      rw [A.source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      rw [D.apply_val b hb]
      have ht := (contDiff_phaseShift (-n)).contDiffAt.comp (D.val b) (hD a ha b hb hab).2
      have hf : ContDiffAt ℝ ∞ A.val (phaseShift (-n) (D.inv (D.val b))) := by
        rw [D.inv_val b hb, hshift ha hb hab, phaseShift_cancel]
        exact (hA a ha b hb hab).1
      exact hf.comp (D.val b) (f := fun y => phaseShift (-n) (D.inv y)) ht
    · intro x hx hy
      rw [A.source] at hx
      rw [D.source] at hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hba⟩ := hy
      have hev : (f (C.Γ a)).val = D.val b := by rw [← hba]; exact D.apply_val b hb
      rw [hev, A.apply_val a ha, A.inv_val a ha, ← hshift ha hb hba.symm]
    · intro x hx hy
      rw [D.source] at hx
      rw [A.source] at hy
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, hab⟩ := hy
      have hev : (e (C.Γ b)).val = A.val a := by rw [← hab]; exact A.apply_val a ha
      rw [hev, D.apply_val b hb, D.inv_val b hb, hshift ha hb hab, phaseShift_cancel]
  · apply compat_of_disjoint
    rw [disjoint_left]
    intro x hx hy
    rw [A.source] at hx
    rw [D.source] at hy
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hbx⟩ := hy
    exact ho ⟨⟨a, ha⟩, ⟨b, hb⟩, hax.trans hbx.symm⟩

def parentValue (q : Ambient) : E4 := !₂[-q.1.im, q.1.re, q.2.re, q.2.im]
def parentInverse (y : E4) : Ambient := ((y 1 : ℂ) - (y 0 : ℂ) * Complex.I, (y 2 : ℂ) + (y 3 : ℂ) * Complex.I)
def childValue (δ θ : ℝ) (q : Ambient) : E4 := !₂[δ - ‖q.2‖, q.1.re, q.1.im, argNear θ q.2]
def childInverse (δ : ℝ) (y : E4) : Ambient := ((y 1 : ℂ) + (y 2 : ℂ) * Complex.I, polar (δ - y 0) (y 3))

theorem parent_inv_val (q : Ambient) : parentInverse (parentValue q) = q := by
  apply Prod.ext <;> apply Complex.ext <;> simp [parentInverse, parentValue]

theorem child_inv_val (δ θ : ℝ) (q : Ambient) : childInverse δ (childValue δ θ q) = q := by
  apply Prod.ext
  · apply Complex.ext <;> simp [childInverse, childValue]
  · change polar (δ - (δ - ‖q.2‖)) (argNear θ q.2) = q.2
    rw [sub_sub_cancel]
    exact polar_reconstruct θ q.2

 theorem contDiff_parentValue : ContDiff ℝ ∞ parentValue := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

 theorem contDiff_parentInverse : ContDiff ℝ ∞ parentInverse := by
  have he (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => (y i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  exact ((he 1).sub ((he 0).mul contDiff_const)).prodMk ((he 2).add ((he 3).mul contDiff_const))

 theorem contDiff_childInverse (δ : ℝ) : ContDiff ℝ ∞ (childInverse δ) := by
  have he (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => (y i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hr : ContDiff ℝ ∞ (fun y : E4 => ((δ - y 0 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (by fun_prop))
  have hc : ContDiff ℝ ∞ (fun y : E4 => (Circle.exp (y 3) : ℂ)) :=
    (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp ((he 3).mul contDiff_const)
  exact ((he 1).add ((he 2).mul contDiff_const)).prodMk (hr.mul hc)

theorem childValue_contDiffAt {δ θ : ℝ} {q : Ambient}
    (hz : q.2 ≠ 0) (ha : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (childValue δ θ) q := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiffAt_const.sub (contDiffAt_snd.norm ℂ hz)
  · exact Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  · exact Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  · exact (contDiffAt_argNear θ ha).comp q contDiffAt_snd

def parentData (C : SeamCollar B s) (τ : ℝ) : ModelData C τ (C.parentChart τ) where
  src := parentPiece s.delta C.ε ∩ phaseWindow τ
  model := fun _ h => ⟨h.1.1, h.2⟩
  source := C.parentChart_source τ
  val := parentValue
  inv := parentInverse
  apply_val := C.parentChart_apply τ
  inv_val := fun q _ => parent_inv_val q

def childData (C : SeamCollar B s) (τ θ : ℝ) : ModelData C τ (C.childChart τ θ) where
  src := childPiece s.delta C.ε θ ∩ phaseWindow τ
  model := fun _ h => ⟨h.1.1, h.2⟩
  source := C.childChart_source τ θ
  val := childValue s.delta θ
  inv := childInverse s.delta
  apply_val := C.childChart_apply τ θ
  inv_val := fun q _ => child_inv_val s.delta θ q

def rimData (C : SeamCollar B s) (τ θ : ℝ) : ModelData C τ (rimChart C τ θ) where
  src := rimSrc C τ θ
  model := rimSrc_model C τ θ
  source := rimChart_source C τ θ
  val := forwardValueExt s.delta θ
  inv := inverseModelExt s.delta
  apply_val := fun q hq => rimChart_apply_val C τ θ hq
  inv_val := fun q hq => inverseModel_rimValue C τ θ ⟨q, hq⟩

def crossingData (C : SeamCollar B s) (τ : ℝ) : ModelData C τ (crossingPatch C τ).half where
  src := crossingSrc C τ
  model := crossingSrc_model C τ
  source := crossing_source C τ
  val := fun q => expMap (ambientEquiv q)
  inv := fun y => ambientEquiv.symm (logMap y)
  apply_val := fun q hq => crossing_apply_val C τ hq
  inv_val := fun _q _ => by rw [AmbientPatch.logMap_expMap, ambientEquiv.symm_apply_apply]

theorem forwardNormal_eq_zero {δ : ℝ} {q : Ambient} :
    forwardNormal δ q = 0 ↔ ‖q.2‖ = δ ∧ q.1.im = 0 := by
  have hrot : (Circle.exp (-(Real.pi / 4)) : ℂ) ≠ 0 := by simp [Circle.coe_exp, Complex.exp_ne_zero]
  constructor
  · intro h
    have hv : ((‖q.2‖ - δ : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hrot)
    have hr := congrArg Complex.re hv
    have hi := congrArg Complex.im hv
    simp at hr hi
    exact ⟨sub_eq_zero.mp hr, hi⟩
  · rintro ⟨hr, hi⟩
    simp [forwardNormal, rotateNormal, hr, hi]

theorem forwardNormal_eq_of_Γeq (C : SeamCollar B s) {a b : Ambient}
    (ha : a ∈ seamModel s.delta C.ε) (hb : b ∈ seamModel s.delta C.ε) (hab : C.Γ a = C.Γ b) :
    forwardNormal s.delta a = forwardNormal s.delta b := by
  obtain ⟨hz, hi, _⟩ := C.inj a ha b hb hab
  simp only [forwardNormal, hz, hi]

theorem parent_normal_ne_zero (C : SeamCollar B s) {q : Ambient}
    (hq : q ∈ parentPiece s.delta C.ε) : forwardNormal s.delta q ≠ 0 := by
  intro he
  obtain ⟨hr, hi⟩ := forwardNormal_eq_zero.mp he
  rcases hq.2 with h | h <;> linarith

theorem child_normal_ne_zero (C : SeamCollar B s) {θ : ℝ} {q : Ambient}
    (hq : q ∈ childPiece s.delta C.ε θ) : forwardNormal s.delta q ≠ 0 := by
  intro he
  have hi := (forwardNormal_eq_zero.mp he).2
  linarith [hq.2.1]

theorem rimData_smooth (C : SeamCollar B s) {τ θ : ℝ} {q : Ambient}
    (hq : q ∈ rimSrc C τ θ) (hne : forwardNormal s.delta q ≠ 0) :
    ContDiffAt ℝ ∞ (rimData C τ θ).val q ∧
      ContDiffAt ℝ ∞ (rimData C τ θ).inv ((rimData C τ θ).val q) := by
  have hs := forwardNormal_mem_sector C hq.1.1
  refine ⟨forwardValueExt_contDiffAt (rimSrc_normal_ne_zero C hq) hq.2.2 (sector_mem_slitPlane hs hne), ?_⟩
  apply inverseModelExt_contDiffAt
  change (((SSLeafPow.pow23 (forwardNormal s.delta q)).re : ℂ) +
    ((SSLeafPow.pow23 (forwardNormal s.delta q)).im : ℂ) * Complex.I) ∈ Complex.slitPlane
  rw [Complex.re_add_im]
  exact pow23_sector_slit hs hne

theorem crossingData_smooth (C : SeamCollar B s) (τ : ℝ) (q : Ambient) :
    ContDiffAt ℝ ∞ (crossingData C τ).val q ∧
      ContDiffAt ℝ ∞ (crossingData C τ).inv ((crossingData C τ).val q) := by
  refine ⟨(contDiff_expMap.comp ambientEquiv.contDiff).contDiffAt, ?_⟩
  apply ambientEquiv.symm.contDiff.contDiffAt.comp _
  exact contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
    (by change 0 < expMap (ambientEquiv q) 0; rw [ThreeStageSmoothAtlas.expMap_zero]; positivity))

theorem childData_smooth (C : SeamCollar B s) {τ θ : ℝ} {q : Ambient}
    (hq : q ∈ (childData C τ θ).src) :
    ContDiffAt ℝ ∞ (childData C τ θ).val q ∧
      ContDiffAt ℝ ∞ (childData C τ θ).inv ((childData C τ θ).val q) := by
  have hz : q.2 ≠ 0 := by
    intro he
    have hh := Complex.slitPlane_ne_zero hq.1.2.2
    exact hh (by rw [he, zero_mul])
  exact ⟨childValue_contDiffAt hz hq.1.2.2, (contDiff_childInverse s.delta).contDiffAt⟩

theorem crossing_parent_compat (C : SeamCollar B s) (τ υ : ℝ) :
    Compat (crossingPatch C τ).half (C.parentChart υ) := by
  apply model_compat C (crossingData C τ) (parentData C υ)
  · intro a _ b _ _; exact crossingData_smooth C τ a
  · intro a _ b _ _; exact ⟨contDiff_parentValue.contDiffAt, contDiff_parentInverse.contDiffAt⟩

theorem crossing_child_compat (C : SeamCollar B s) (τ υ θ : ℝ) :
    Compat (crossingPatch C τ).half (C.childChart υ θ) := by
  apply model_compat C (crossingData C τ) (childData C υ θ)
  · intro a _ b _ _; exact crossingData_smooth C τ a
  · intro a _ b hb _; exact childData_smooth C hb

theorem rim_parent_compat (C : SeamCollar B s) (τ θ υ : ℝ) :
    Compat (rimChart C τ θ) (C.parentChart υ) := by
  apply model_compat C (rimData C τ θ) (parentData C υ)
  · intro a ha b hb hab
    apply rimData_smooth C ha
    rw [forwardNormal_eq_of_Γeq C ha.1.1 hb.1.1 hab]
    exact parent_normal_ne_zero C hb.1
  · intro a _ b _ _; exact ⟨contDiff_parentValue.contDiffAt, contDiff_parentInverse.contDiffAt⟩

theorem rim_child_compat (C : SeamCollar B s) (τ θ υ φ : ℝ) :
    Compat (rimChart C τ θ) (C.childChart υ φ) := by
  apply model_compat C (rimData C τ θ) (childData C υ φ)
  · intro a ha b hb hab
    apply rimData_smooth C ha
    rw [forwardNormal_eq_of_Γeq C ha.1.1 hb.1.1 hab]
    exact child_normal_ne_zero C hb.1
  · intro a _ b hb _; exact childData_smooth C hb

 theorem rim_base (C : SeamCollar B s) (τ θ : ℝ) :
    ∀ j, Compat (rimChart C τ θ) (B.chart j) :=
  rim_base_of_piece_compat C τ θ (rim_parent_compat C τ θ) (rim_child_compat C τ θ)


theorem seamLocus_subset_blockBoundary : seamLocus T m ⊆ PlacementContractR3.blockBoundary T m := by
  intro x hx
  obtain ⟨t, a, rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨t.d + 1, by have ht := t.hd; omega⟩, mem_iUnion.mpr
    ⟨t.w, _, correctedMark_mem_boundary (T.sign (t.d + 1) t.w) a, rfl⟩⟩

theorem canonChart_off_seams (d : ℕ) (hd : d ≤ m) (v : FiniteBranchingPlumbingTower.Vertex T d)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) {x : Stage T m}
    (hx : x ∈ (canonChart T m d hd v b).source) : x ∉ seamLocus T m := by
  intro hs
  exact interiorImage_not_blockBoundary T m d hd v (canonChart_source_subset T m d hd v b hx)
    (seamLocus_subset_blockBoundary hs)

theorem canon_compat_of_base (e : OpenPartialHomeomorph (Stage T m) H4)
    (he : ∀ j, Compat e (B.chart j)) (d : ℕ) (hd : d ≤ m) (v : FiniteBranchingPlumbingTower.Vertex T d)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) : Compat e (canonChart T m d hd v b) := by
  apply compat_of_local
  intro y hy
  have hoff := canonChart_off_seams d hd v b hy.2
  obtain ⟨j, hj⟩ := B.cover (e.symm y) hoff
  exact ⟨B.chart j, hj, he j, B.canon j d hd v b⟩

theorem rim_canon_compat (C : SeamCollar B s) (τ θ : ℝ)
    (d : ℕ) (hd : d ≤ m) (v : FiniteBranchingPlumbingTower.Vertex T d)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    Compat (rimChart C τ θ) (canonChart T m d hd v b) :=
  canon_compat_of_base _ (rim_base C τ θ) d hd v b

end Poincare4D.SSRimBase
