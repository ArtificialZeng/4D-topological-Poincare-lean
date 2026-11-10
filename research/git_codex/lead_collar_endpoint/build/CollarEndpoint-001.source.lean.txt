import CommonQuotientTarget

/-! Elementary adapters only: no arbitrary collar-extension theorem and no
actual common-quotient/recognition producer is proved. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CollarEndpoint
open ThreadingContract FiniteBranchingPlumbingTower GlobalSelfPlumbing
universe u v
variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}
  {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]

/-- Compose the supplied initial recognition with the inverse of its supplied
ambient transition extension. This does not produce that extension. -/
def normalizeByExtension (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    (A : OpenHandle Q ≃ₜ OpenHandle Q) (hA : FullTransitionEquation P e₀ A) :
    RelativeOpenStandard P where
  e := e₀.trans A.symm
  collar_eq := by
    intro x
    change A.symm (e₀ (P.collar x)) = x.val
    exact A.injective (by simpa using (hA x).symm)

/-- Exactly the full-collar criterion; there is no setwise-pair or arbitrary
collar-uniqueness hypothesis hidden in either direction. -/
theorem normalization_iff (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) :
    normalizationStatement P e₀ := by
  constructor
  · rintro ⟨s⟩
    refine ⟨s.e.symm.trans e₀, ?_⟩
    intro x
    change e₀ (s.e.symm x.val) = e₀ (P.collar x)
    exact congrArg e₀ (s.e.symm_apply_eq.mpr (s.collar_eq x).symm)
  · rintro ⟨A,hA⟩
    exact ⟨normalizeByExtension P e₀ A hA⟩

/-- A full solution restricts to a selected window, with the same e and collar. -/
def restrictToWindow {P : OpenCassonPlacement F X} (s : RelativeOpenStandard P)
    {ρ : ℝ} (w : CollarWindow F ρ) : RelativeOnWindow P w where
  e := s.e
  collar_eq := fun x => s.collar_eq (windowInCollar w x)

def normalizeOnWindow (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    {ρ : ℝ} (w : CollarWindow F ρ) (A : OpenHandle Q ≃ₜ OpenHandle Q)
    (hA : WindowTransitionEquation P e₀ w A) : RelativeOnWindow P w where
  e := e₀.trans A.symm
  collar_eq := by
    intro x
    change A.symm (e₀ (P.collar (windowInCollar w x))) = x.val
    exact A.injective (by simpa using (hA x).symm)

theorem window_normalization_iff (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    {ρ : ℝ} (w : CollarWindow F ρ) :
    Nonempty (RelativeOnWindow P w) ↔ WindowAdmissible P e₀ w := by
  constructor
  · rintro ⟨s⟩
    refine ⟨s.e.symm.trans e₀, ?_⟩
    intro x
    change e₀ (s.e.symm x.val) = e₀ (P.collar (windowInCollar w x))
    exact congrArg e₀ (s.e.symm_apply_eq.mpr (s.collar_eq x).symm)
  · rintro ⟨A,hA⟩
    exact ⟨normalizeOnWindow P e₀ w A hA⟩

theorem full_extension_on_window {P : OpenCassonPlacement F X} {e₀ : X ≃ₜ OpenHandle Q}
    {A : OpenHandle Q ≃ₜ OpenHandle Q} (hA : FullTransitionEquation P e₀ A)
    {ρ : ℝ} (w : CollarWindow F ρ) : WindowTransitionEquation P e₀ w A :=
  fun x => hA (windowInCollar w x)

/-- Every normal point of the compact disk lies in the chosen open normal
window, on the radial subcollar. This checks the strict normal-room condition. -/
def compactCollarInWindow {ρ : ℝ} (w : CollarWindow F ρ) (z : CompactHandle Q ρ)
    (hz : w.cut < ‖(z.1 : ℂ)‖) : WindowDomain w :=
  ⟨compactInOpen Q ρ (w.compact_lt.trans w.normal_lt) z,
    hz, (mem_closedBall_zero_iff.mp z.2.property).trans_lt w.compact_lt⟩

theorem window_compact_equation {P : OpenCassonPlacement F X} {ρ : ℝ}
    {w : CollarWindow F ρ} (s : RelativeOnWindow P w) (z : CompactHandle Q ρ)
    (hz : w.cut < ‖(z.1 : ℂ)‖) :
    s.e (P.collar (windowInCollar w (compactCollarInWindow w z hz))) =
      compactInOpen Q ρ (w.compact_lt.trans w.normal_lt) z :=
  s.collar_eq (compactCollarInWindow w z hz)

/-- One positive constant majorant chooses one homeomorphism on each side.
Small error is not used to establish collar equality: the relative clauses are. -/
def chooseAlignedApproximants {P : OpenCassonPlacement F X} {Y : Type v} [MetricSpace Y]
    (D : CommonQuotientInput P Y) : AlignedApproximants D := by
  classical
  let ha := D.alpha_relative (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  let hb := D.beta_relative (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  exact ⟨Classical.choose ha, Classical.choose hb,
    fun x => (Classical.choose_spec ha).2 x.val (mem_range_self x),
    fun x => (Classical.choose_spec hb).2 (P.collar x) (mem_range_self x)⟩

/-- The single-Y composition. The quotient maps are NEVER inverted. -/
def ofAlignedApproximants {P : OpenCassonPlacement F X} {Y : Type v} [MetricSpace Y]
    {D : CommonQuotientInput P Y} (L : AlignedApproximants D) : RelativeOpenStandard P where
  e := L.b.trans L.a.symm
  collar_eq := by
    intro x
    change L.a.symm (L.b (P.collar x)) = x.val
    apply L.a.injective
    simpa using (L.beta_eq x).trans ((D.collar_eq x).symm.trans (L.alpha_eq x).symm)

/-- Official elementary consumer of the common-quotient input record. No actual
q-alpha/q-beta, relative approximation or common quotient is constructed here. -/
def ofCommonQuotient {P : OpenCassonPlacement F X} {Y : Type v} [MetricSpace Y]
    (D : CommonQuotientInput P Y) : RelativeOpenStandard P :=
  ofAlignedApproximants (chooseAlignedApproximants D)

theorem commonQuotientConsumerStatement_holds (P : OpenCassonPlacement F X)
    (Y : Type v) [MetricSpace Y] : commonQuotientConsumerStatement P Y :=
  fun D => ⟨ofCommonQuotient D⟩

theorem ofCommonQuotient_formula {P : OpenCassonPlacement F X} {Y : Type v} [MetricSpace Y]
    (D : CommonQuotientInput P Y) (x : X) :
    (ofCommonQuotient D).e x =
      (chooseAlignedApproximants D).a.symm ((chooseAlignedApproximants D).b x) := rfl

end Poincare4D.CollarEndpoint
