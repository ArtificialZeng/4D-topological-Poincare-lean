import ThickHandleOverlap

noncomputable section
set_option autoImplicit false
open Set Metric Function
open scoped ContinuousMap

universe u
namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology
open unitInterval

/-- The original radial push acts ONLY on the core coordinate. -/
def pushHandle (k l : ℕ) (t : I) (d : Handle.StandardHandle k l) :
    Handle.StandardHandle k l := (CellAttachment.outerPushCell k t d.1,d.2)

@[simp] theorem pushHandle_zero (k l : ℕ) (d : Handle.StandardHandle k l) :
    pushHandle k l 0 d=d := by
  exact Prod.ext (CellAttachment.outerPushCell_zero k d.1) rfl

theorem pushHandle_boundary (k l : ℕ) (t : I) (a : Handle.AttachingRegion k l) :
    pushHandle k l t (Handle.attachingInclusion k l a)=Handle.attachingInclusion k l a := by
  exact Prod.ext (CellAttachment.outerPushCell_boundary k t a.1) rfl

theorem continuous_pushHandle (k l : ℕ) :
    Continuous (fun p : I × Handle.StandardHandle k l=>pushHandle k l p.1 p.2) :=
  ((CellAttachment.continuous_outerPushCell k).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

def pushRaw {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    I × (Handle.StandardHandle k l ⊕ X) → H.Space k l φ
  | (t,Sum.inl d)=>Handle.cell φ (pushHandle k l t d)
  | (_,Sum.inr x)=>Handle.lower φ x

theorem continuous_pushRaw {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Continuous (pushRaw k l φ) := by
  have hc : Continuous (Sum.elim
      (fun p : I × Handle.StandardHandle k l=>Handle.cell φ (pushHandle k l p.1 p.2))
      (fun p : I × X=>Handle.lower φ p.2)) := by
    exact ((Handle.continuous_cell φ).comp (continuous_pushHandle k l)).sumElim
      ((Handle.continuous_lower φ).comp continuous_snd)
  let e : I × (Handle.StandardHandle k l ⊕ X) ≃ₜ
      (I × Handle.StandardHandle k l) ⊕ (I × X) := Homeomorph.prodSumDistrib
  have heq : (Sum.elim
      (fun p : I × Handle.StandardHandle k l=>Handle.cell φ (pushHandle k l p.1 p.2))
      (fun p : I × X=>Handle.lower φ p.2)) ∘ e = pushRaw k l φ := by
    funext p
    rcases p with ⟨t,z⟩
    cases z <;> rfl
  rw [←heq]
  exact hc.comp e.continuous

theorem pushRaw_related {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X)
    (t : I) (a b : Handle.StandardHandle k l ⊕ X)
    (hab : adjunctionRel (Handle.attachingInclusion k l) φ a b) :
    pushRaw k l φ (t,a)=pushRaw k l φ (t,b) := by
  rcases hab with ⟨x,hx|hx⟩ <;> rcases hx with ⟨rfl,rfl⟩
  · rw [pushRaw,pushHandle_boundary]
    exact Handle.adjunction_coherence φ x
  · rw [pushRaw,pushHandle_boundary]
    exact (Handle.adjunction_coherence φ x).symm

def push {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    I × H.Space k l φ → H.Space k l φ :=
  fun p=>Quot.lift (fun z=>pushRaw k l φ (p.1,z)) (pushRaw_related k l φ p.1) p.2

theorem continuous_push {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Continuous (push k l φ) := by
  apply (isQuotientMap_adjunctionMk (Handle.attachingInclusion k l) φ).continuous_lift_prod_right
  exact continuous_pushRaw k l φ

@[simp] theorem push_zero {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (q : H.Space k l φ) : push k l φ (0,q)=q := by
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl d =>
    change Handle.cell φ (pushHandle k l 0 d)=Handle.cell φ d
    rw [pushHandle_zero]
  | inr x => rfl

@[simp] theorem push_lower {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (t : I) (x : X) :
    push k l φ (t,Handle.lower φ x)=Handle.lower φ x := rfl

theorem push_mem_outer {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X)
    (t : I) (q : H.Space k l φ) (hq : q∈outer k l φ) : push k l φ (t,q)∈outer k l φ := by
  refine Quot.inductionOn q ?_ hq
  intro z hz
  cases z with
  | inl d =>
    change (1/3:ℝ)<‖(d.1 : EuclideanSpace ℝ (Fin k))‖ at hz
    have hstay : 0≤(t:ℝ)*(1-‖(d.1 : EuclideanSpace ℝ (Fin k))‖) :=
      mul_nonneg t.2.1 (sub_nonneg.mpr d.1.2)
    change (1/3:ℝ)<‖(CellAttachment.outerPushCell k t d.1 : EuclideanSpace ℝ (Fin k))‖
    rw [CellAttachment.outerPushCell_norm_of_gt k t d.1 hz]
    linarith
  | inr x => change (1/3:ℝ)<1;norm_num

def pushRestricted {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    I × outer k l φ → outer k l φ :=
  fun p=>⟨push k l φ (p.1,p.2),push_mem_outer k l φ p.1 p.2 p.2.2⟩

theorem continuous_pushRestricted {X : Type u} [TopologicalSpace X] (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) : Continuous (pushRestricted k l φ) :=
  ((continuous_push k l φ).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

@[simp] theorem pushRestricted_zero {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (q : outer k l φ) :
    pushRestricted k l φ (0,q)=q := Subtype.ext (push_zero k l φ q)

/-- A quotient-invariant code proves genuine original lower injectivity,
without any restriction on the normal-coordinate dependence of phi. -/
def lowerCodeRaw {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    Handle.StandardHandle k l ⊕ X → Option X
  | Sum.inl d=>if h : ‖(d.1 : EuclideanSpace ℝ (Fin k))‖=1 then
      some (φ (⟨d.1,h⟩,d.2)) else none
  | Sum.inr x=>some x

theorem lowerCodeRaw_related {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X)
    (a b : Handle.StandardHandle k l ⊕ X)
    (hab : adjunctionRel (Handle.attachingInclusion k l) φ a b) :
    lowerCodeRaw k l φ a=lowerCodeRaw k l φ b := by
  rcases hab with ⟨x,hx|hx⟩ <;> rcases hx with ⟨rfl,rfl⟩
  all_goals simp [lowerCodeRaw,Handle.attachingInclusion,cellBoundaryInclusion,x.1.2]

def lowerCode {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    H.Space k l φ → Option X := Quot.lift (lowerCodeRaw k l φ) (lowerCodeRaw_related k l φ)

@[simp] theorem lowerCode_lower {X : Type u} (k l : ℕ)
    (φ : Handle.AttachingRegion k l→X) (x : X) :
    lowerCode k l φ (Handle.lower φ x)=some x := rfl

theorem lower_injective {X : Type u} (k l : ℕ) (φ : Handle.AttachingRegion k l→X) :
    Injective (Handle.lower φ) := by
  intro x y h
  have hc:=congrArg (lowerCode k l φ) h
  simpa using hc

end Poincare4D.ThickHighHandlePi1
