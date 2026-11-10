import AnnularGapBounds

/-! Annular saturation is proved on the three generators before passing to
finite equivalence chains. No shrinking or approximation hypothesis is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals

/-- Wh generators have a single height and their spatial coordinates lie inside
the core frame. Height constancy, not the padded stage-height bound, is essential. -/
theorem wh_generator_annular
    {P : List Bool → Set (List Step)} (hP : IsPathDesign P) {X Y : Ambient}
    (h : ∀ n : ℕ, SameStagePiece P n X Y) : X ∈ annularDomain ↔ Y ∈ annularDomain := by
  have ht := Poincare4D.IdealDesign.same_height hP h
  obtain ⟨e, p, _, _, hx, hy⟩ := h 0
  have hxs : ‖X.2.2‖ < 4 := ((piece4_subset_coreU e p hx).2).trans (by norm_num)
  have hys : ‖Y.2.2‖ < 4 := ((piece4_subset_coreU e p hy).2).trans (by norm_num)
  constructor
  · intro hX
    exact ⟨ht ▸ hX.1, ht ▸ hX.2.1, hys⟩
  · intro hY
    exact ⟨ht.symm ▸ hY.1, ht.symm ▸ hY.2.1, hxs⟩

/-- Every placed disk lies wholly in the annular domain, including its boundary. -/
theorem placedDisk_subset_annularDomain
    {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
    {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) : placedDisk p (θ e p) ⊆ annularDomain := by
  intro X hX
  have ht := placedDisk_height_mem_Ioo hρ hF hp hX
  have hs := (placedDisk_subset_coreU hn hρ hF hp hX).2
  exact ⟨ht.1, ht.2, hs.trans (by norm_num)⟩

/-- Disk generators preserve annular membership: both endpoints are in the
annulus by the strict disk-height tolerance and spatial support. -/
theorem disk_generator_annular
    {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
    {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) {X Y : Ambient}
    (hX : X ∈ placedDisk p (θ e p)) (hY : Y ∈ placedDisk p (θ e p)) :
    X ∈ annularDomain ↔ Y ∈ annularDomain :=
  iff_of_true (placedDisk_subset_annularDomain hn hρ hF hp hX)
    (placedDisk_subset_annularDomain hn hρ hF hp hY)

/-- Closed holes, including both endpoint Wh faces, have strict annular height
because every finite-word gap is contained in (0,1). -/
theorem closedHole_subset_annularDomain (e : List Bool) (p : List Step) : closedHole e p ⊆ annularDomain := by
  intro X hX
  have ht : X.2.1 ∈ closedGap e := hX.2
  have hs := (closedHole_subset_coreU e p hX).2
  exact ⟨(zero_lt_leftEndpoint e).trans_le ht.1,
    ht.2.trans_lt (rightEndpoint_lt_one e), hs.trans (by norm_num)⟩

/-- Hole generators preserve annular membership, with no open-gap substitution. -/
theorem hole_generator_annular (e : List Bool) (p : List Step) {X Y : Ambient}
    (hX : X ∈ closedHole e p) (hY : Y ∈ closedHole e p) : X ∈ annularDomain ↔ Y ∈ annularDomain :=
  iff_of_true (closedHole_subset_annularDomain e p hX) (closedHole_subset_annularDomain e p hY)

/-- Membership in the annulus is constant along the actual equivalence closure,
not merely on one Wh/disk/hole generator. -/
theorem ambientMinusRel_annular_iff
    {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    (hA : AdmissibleDesign P θ) {X Y : Ambient} (h : AmbientMinusRel P θ X Y) :
    X ∈ annularDomain ↔ Y ∈ annularDomain := by
  obtain ⟨hP, hn, ρ, ε, κ, W, hρ, hF, _⟩ := hA
  have hg : ∀ X Y : Ambient, AmbientMinusGen P θ X Y → (X ∈ annularDomain ↔ Y ∈ annularDomain) := by
    intro X Y hgen
    rcases hgen with hwh | ⟨e, p, hp, hx, hy⟩ | ⟨e, p, _, hx, hy⟩
    · exact wh_generator_annular hP hwh
    · exact disk_generator_annular hn hρ hF hp hx hy
    · exact hole_generator_annular e p hx hy
  induction h with
  | rel X Y hgen => exact hg X Y hgen
  | refl X => rfl
  | symm X Y h ih => exact ih.symm
  | trans X Y Z hXY hYZ ihXY ihYZ => exact ihXY.trans ihYZ

/-- The exact frozen target. No Step 3, shrinking, quotient or extra success
hypothesis has been added. -/
theorem annularSaturation_holds : annularSaturationTarget := by
  intro P θ hA X Y hX hXY
  exact (ambientMinusRel_annular_iff hA hXY).mp hX

end Poincare4D.IdealHandleModel
