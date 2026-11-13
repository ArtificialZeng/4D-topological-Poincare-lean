import SmoothStageTargets
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.SSLeafCrossing
open SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open GlobalSelfPlumbing (Ambient)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

def crossingSrc (C : SeamCollar B s) (τ : ℝ) : Set Ambient :=
  {q | |q.1.im| < C.ε ∧ ‖q.2‖ < s.delta ∧ |q.1.re - τ| < 1 / 4}

theorem crossingSrc_model (C : SeamCollar B s) (τ : ℝ) :
    crossingSrc C τ ⊆ seamModel s.delta C.ε ∩ phaseWindow τ := by
  rintro q ⟨hi, hz, ht⟩
  exact ⟨⟨hi, by linarith [C.ε_pos], Or.inr hz.le⟩, ht⟩

theorem crossingSrc_eq (C : SeamCollar B s) (τ : ℝ) :
    crossingSrc C τ = seamModel s.delta C.ε ∩ phaseWindow τ ∩ {q | ‖q.2‖ < s.delta} := by
  ext q
  exact ⟨fun h => ⟨crossingSrc_model C τ h, h.2.1⟩,
    fun h => ⟨h.1.1.1, h.2, h.1.2⟩⟩

theorem isOpen_crossingSrc (C : SeamCollar B s) (τ : ℝ) : IsOpen (crossingSrc C τ) := by
  change IsOpen ({q : Ambient | |q.1.im| < C.ε} ∩
    ({q : Ambient | ‖q.2‖ < s.delta} ∩ {q : Ambient | |q.1.re - τ| < 1 / 4}))
  apply IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

def crossingPatch (C : SeamCollar B s) (τ : ℝ) : AmbientPatch (Stage T m) where
  src := crossingSrc C τ
  map q := C.Γ q
  isOpen_src := isOpen_crossingSrc C τ
  nonempty := ⟨⟨((τ : ℂ), 0), by
    change |(τ : ℂ).im| < C.ε ∧ ‖(0 : ℂ)‖ < s.delta ∧ |(τ : ℂ).re - τ| < 1 / 4
    simpa using And.intro C.ε_pos (And.intro (lt_trans C.ε_pos C.ε_lt) (by norm_num : (0 : ℝ) < 1 / 4))⟩⟩
  emb := (C.emb τ).comp (IsOpenEmbedding.inclusion (crossingSrc_model C τ)
    ((isOpen_crossingSrc C τ).preimage continuous_subtype_val))

theorem crossing_source (C : SeamCollar B s) (τ : ℝ) :
    (crossingPatch C τ).half.source = C.Γ '' crossingSrc C τ := by
  rw [AmbientPatch.half_source]
  ext x
  exact ⟨fun ⟨q, h⟩ => ⟨q, q.property, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩⟩

theorem integer_unique (C : SeamCollar B s) {τ υ : ℝ}
    {p q p' q' : Ambient} (hp : p ∈ crossingSrc C τ) (hq : q ∈ crossingSrc C υ)
    (hp' : p' ∈ crossingSrc C τ) (hq' : q' ∈ crossingSrc C υ)
    {n k : ℤ} (hn : q.1.re = p.1.re + n) (hk : q'.1.re = p'.1.re + k) : n = k := by
  have a := abs_lt.mp hp.2.2
  have b := abs_lt.mp hq.2.2
  have c := abs_lt.mp hp'.2.2
  have d := abs_lt.mp hq'.2.2
  have h1 : (n : ℝ) < (k : ℝ) + 1 := by linarith
  have h2 : (k : ℝ) < (n : ℝ) + 1 := by linarith
  have i1 : n < k + 1 := by exact_mod_cast h1
  have i2 : k < n + 1 := by exact_mod_cast h2
  omega

theorem crossing_compat (C : SeamCollar B s) (τ υ : ℝ) :
    Compat (crossingPatch C τ).half (crossingPatch C υ).half := by
  classical
  let A := crossingPatch C τ
  let D := crossingPatch C υ
  by_cases ho : ∃ (p : A.src) (q : D.src), A.map p = D.map q
  · obtain ⟨p, q, hpq⟩ := ho
    obtain ⟨_, _, n, hn⟩ := C.inj p (crossingSrc_model C τ p.property).1 q
      (crossingSrc_model C υ q.property).1 hpq
    have transition : ∀ (a : A.src) (b : D.src), A.map a = D.map b →
        (b : Ambient) = (a.1.1 + (n : ℂ), a.1.2) := by
      intro a b hab
      obtain ⟨hz, hi, k, hk⟩ := C.inj a (crossingSrc_model C τ a.property).1 b
        (crossingSrc_model C υ b.property).1 hab
      have he : n = k := integer_unique C p.property q.property a.property b.property hn hk
      subst k
      apply Prod.ext
      · apply Complex.ext
        · simpa using hk
        · simpa using hi
      · exact hz
    apply AmbientPatch.half_compat A D
      (fun a => (a.1 + (n : ℂ), a.2)) (fun b => (b.1 - (n : ℂ), b.2))
      (by fun_prop) (by fun_prop) transition
    intro b a hab
    have h := transition a b hab.symm
    rw [h]
    simp
  · apply AmbientPatch.half_compat A D id id contDiff_id contDiff_id
    · intro p q h; exact False.elim (ho ⟨p, q, h⟩)
    · intro q p h; exact False.elim (ho ⟨p, q, h.symm⟩)
end Poincare4D.SSLeafCrossing
