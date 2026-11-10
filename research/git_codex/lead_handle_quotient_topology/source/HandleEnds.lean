import HandleKernel
import IdealAmbientCore
import IdealWhDisks
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem gap_end_buffers (e : List Bool) :
    rightEndpoint e - leftEndpoint e ≤ leftEndpoint e ∧
    rightEndpoint e + (rightEndpoint e - leftEndpoint e) ≤ 1 := by
  have h0 := wordMap_nonneg (le_refl (0 : ℝ)) e
  have h1 := wordMap_le_one (le_refl (1 : ℝ)) e
  rw [wordMap_affine e 1] at h1
  rw [Poincare4D.IdealDesign.leftEndpoint_eq, Poincare4D.IdealDesign.rightEndpoint_eq]
  constructor <;> linarith

theorem disk_height_inside (hA : AdmissibleDesign P θ) {e : List Bool} {p : List Step}
    (hp : p ∈ P e) {X : Ambient} (hX : X ∈ placedDisk p (θ e p)) : X.2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hP,hn,ρ,eps,κ,W,hρ,hF,hS⟩ := hA
  rcases hX with ⟨u,⟨v,hv,rfl⟩,rfl⟩
  change 0 < θ e p v ∧ θ e p v < 1
  obtain ⟨y,hy,hd⟩ := hF.2.2.2 e p hp v
  have he := (hF.1 e).2.2
  have hlt := hρ e
  have hb := gap_end_buffers e
  have hd' := abs_lt.1 hd
  change leftEndpoint e ≤ y ∧ y ≤ rightEndpoint e at hy
  constructor <;> linarith [hb.1,hb.2,hy.1,hy.2,hd'.1,hd'.2]

theorem hole_height_inside {e : List Bool} {p : List Step} {X : Ambient}
    (hX : X ∈ closedHole e p) : X.2.1 ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (zero_lt_leftEndpoint e) hX.2.1,
    lt_of_le_of_lt hX.2.2 (rightEndpoint_lt_one e)⟩

theorem minusGen_end_invariant (hA : AdmissibleDesign P θ) {X Y : Ambient}
    (h : AmbientMinusGen P θ X Y) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    X.2.1 = t ↔ Y.2.1 = t := by
  rcases h with h | ⟨e,p,hp,hx,hy⟩ | ⟨e,p,hp,hx,hy⟩
  · rw [same_height hA.1 h]
  · have hx' := disk_height_inside hA hp hx
    have hy' := disk_height_inside hA hp hy
    constructor <;> intro he
    · exact False.elim (ht (he ▸ hx'))
    · exact False.elim (ht (he ▸ hy'))
  · have hx' := hole_height_inside hx
    have hy' := hole_height_inside hy
    constructor <;> intro he
    · exact False.elim (ht (he ▸ hx'))
    · exact False.elim (ht (he ▸ hy'))

theorem minus_end_invariant (hA : AdmissibleDesign P θ) {X Y : Ambient}
    (h : AmbientMinusRel P θ X Y) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    X.2.1 = t ↔ Y.2.1 = t := by
  induction h with
  | rel X Y h => exact minusGen_end_invariant hA h ht
  | refl => rfl
  | symm X Y h ih => exact ih.symm
  | trans X Y Z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem minus_inside_invariant (hA : AdmissibleDesign P θ) {X Y : Ambient}
    (h : AmbientMinusRel P θ X Y) : X.2.1 ∈ Ioo (0 : ℝ) 1 ↔ Y.2.1 ∈ Ioo (0 : ℝ) 1 := by
  induction h with
  | rel X Y h =>
    rcases h with h | ⟨e,p,hp,hx,hy⟩ | ⟨e,p,hp,hx,hy⟩
    · rw [same_height hA.1 h]
    · exact iff_of_true (disk_height_inside hA hp hx) (disk_height_inside hA hp hy)
    · exact iff_of_true (hole_height_inside hx) (hole_height_inside hy)
  | refl => rfl
  | symm X Y h ih => exact ih.symm
  | trans X Y Z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem admissible_support (hA : AdmissibleDesign P θ) {X Y : Ambient}
    (h : AmbientMinusRel P θ X Y) (hne : X ≠ Y) : X ∈ coreU ∧ Y ∈ coreU := by
  obtain ⟨hP,hn,ρ,eps,κ,W,hρ,hF,hS⟩ := hA
  exact (idealAmbientRelation_holds P hP hn ρ eps κ W θ hρ hF).1 X Y h hne

theorem annular_rel_invariant (hA : AdmissibleDesign P θ) {X Y : Ambient}
    (h : AmbientMinusRel P θ X Y) (hX : X ∈ annularDomain) : Y ∈ annularDomain := by
  by_cases he : X = Y
  · exact he ▸ hX
  · have hs := admissible_support hA h he
    exact ⟨((minus_inside_invariant hA h).1 ⟨hX.1,hX.2.1⟩).1,
      ((minus_inside_invariant hA h).1 ⟨hX.1,hX.2.1⟩).2,hs.2.2.trans (by norm_num)⟩

end Poincare4D.IdealHandleModel
