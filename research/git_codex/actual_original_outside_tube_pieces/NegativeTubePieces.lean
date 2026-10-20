import ActualOriginalTransverseEndTubes
import RegularArcSubtube
import FiniteNegativeExcursions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalOutsideTubePieces
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes RegularArcSubtube
variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- Produced positive excursion decomposition on one FIXED actual parent
whole tube. No new tube/normal frame/radius is selected. -/
structure NegativeTubePieces (f:M→ℝ)(a:ℝ)(V:Set M)
    {D:Set M}{p q:M}(T:RegularArcTube D p q) where
  count : ℕ
  positive : 0<count
  left : Fin count→ℝ
  right : Fin count→ℝ
  bounds : ∀i,0<left i ∧ left i<right i ∧ right i<1
  feet : ∀i,f (T.center (left i))=a ∧ f (T.center (right i))=a
  signs : ∀i,deriv (fun t=>f (T.center t)) (left i)<0 ∧
    0<deriv (fun t=>f (T.center t)) (right i)
  separated : ∀i j,i<j → right i<left j
  exact_negative : {t:ℝ|t∈Icc (0:ℝ) 1 ∧ f (T.center t)<a}=
    ⋃i:Fin count,Ioo (left i) (right i)
  parent_range : tubeRange T⊆V

/-- Deterministic SAME-chart/radius restriction for each actual excursion. -/
def NegativeTubePieces.piece {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T)(i:Fin B.count) :
    RegularArcTube D (T.center (B.left i)) (T.center (B.right i)) :=
  subTube T (B.left i) (B.right i) (B.bounds i).1.le (B.bounds i).2.1 (B.bounds i).2.2.le

theorem NegativeTubePieces.piece_radius {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T)(i:Fin B.count) :
    (B.piece i).radius=T.radius := rfl

theorem NegativeTubePieces.piece_map {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T)(i:Fin B.count)
    (z:ClosedArcTubeDomain T.radius) :
    arcTubeMap 𝓘(ℝ,Euclidean4) (B.piece i).chart T.radius z=
      T.chart (affineTime (B.left i) (B.right i) z.1.val,z.2.val) := rfl

theorem NegativeTubePieces.piece_range_parent {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T)(i:Fin B.count) :
    tubeRange (B.piece i)⊆tubeRange T :=
  tubeRange_subTube_subset T _ _ (B.bounds i).1.le (B.bounds i).2.1 (B.bounds i).2.2.le

theorem NegativeTubePieces.piece_range {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T)(i:Fin B.count) :
    tubeRange (B.piece i)⊆V := (B.piece_range_parent i).trans B.parent_range

theorem NegativeTubePieces.pieces_disjoint {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}
    {T:RegularArcTube D p q}(B:NegativeTubePieces f a V T) :
    Pairwise fun i j=>Disjoint (tubeRange (B.piece i)) (tubeRange (B.piece j)) :=
  pairwise_disjoint_subTube_ranges T B.left B.right (fun i=>(B.bounds i).1.le)
    (fun i=>(B.bounds i).2.1) (fun i=>(B.bounds i).2.2.le) B.separated

theorem NegativeTubePieces.negative_on_original_interval
    {f:M→ℝ}{a:ℝ}{V D:Set M}{p q:M}{T:RegularArcTube D p q}
    (B:NegativeTubePieces f a V T)(i:Fin B.count){t:ℝ}(ht:t∈Ioo (B.left i) (B.right i)) :
    f (T.center t)<a := by
  have hm : t∈{t:ℝ|t∈Icc (0:ℝ) 1 ∧ f (T.center t)<a} := by
    rw [B.exact_negative]
    exact mem_iUnion.mpr ⟨i,ht⟩
  exact hm.2

/-- DS129 is actually consumed on the given real parent tube. A genuine
negative point is only an intermediate positivity premise; the original-R
consumer supplies it internally from physical component separation. -/
theorem exists_negative_tube_pieces {f:M→ℝ}
    (hf:ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)(a:ℝ)
    {V D:Set M}{p q:M}(T:RegularArcTube D p q)(hrange:tubeRange T⊆V)
    (htrans:∀t∈Icc (0:ℝ) 1,f (T.center t)=a → deriv (fun s=>f (T.center s)) t≠0)
    (h0:a<f p)(h1:a<f q)
    (hneg:∃t∈Ioo (0:ℝ) 1,f (T.center t)<a) :
    Nonempty (NegativeTubePieces f a V T) := by
  have hphi : ContDiff ℝ 1 (fun t=>f (T.center t)) :=
    (hf.comp T.smooth).contDiff.of_le (by norm_num)
  obtain ⟨N,l,r,hprops,hsep,hunion⟩ := finite_negative_excursions _ hphi a htrans
    (by rw [T.initial];exact h0) (by rw [T.terminal];exact h1)
  have hN : 0<N := by
    obtain ⟨t,ht,hft⟩ := hneg
    have hm : t∈⋃i:Fin N,Ioo (l i) (r i) := by
      rw [←hunion]
      exact ⟨⟨ht.1.le,ht.2.le⟩,hft⟩
    obtain ⟨i,_⟩ := mem_iUnion.mp hm
    have hi := i.is_lt
    omega
  exact ⟨⟨N,hN,l,r,fun i=>⟨(hprops i).1,(hprops i).2.1,(hprops i).2.2.1⟩,
    fun i=>⟨(hprops i).2.2.2.1,(hprops i).2.2.2.2.1⟩,
    fun i=>⟨(hprops i).2.2.2.2.2.1,(hprops i).2.2.2.2.2.2⟩,
    hsep,hunion,hrange⟩⟩

/-- Actual pairwise disjoint images across the entire dependent finite family
of old parents and excursion pieces, including pieces of the same parent. -/
theorem family_pieces_disjoint {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}(T:∀i,RegularArcTube D (p i) (q i))(V:Fin N→Set M)
    (B:∀i,NegativeTubePieces f a (V i) (T i))
    (hdisj:Pairwise fun i j=>Disjoint (tubeRange (T i)) (tubeRange (T j))) :
    Pairwise fun (x y:Σi:Fin N,Fin (B i).count)=>
      Disjoint (tubeRange ((B x.1).piece x.2)) (tubeRange ((B y.1).piece y.2)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ hne
  by_cases hij:i=j
  · subst j
    apply (B i).pieces_disjoint
    intro hkl
    apply hne
    cases hkl
    rfl
  · exact (hdisj hij).mono ((B i).piece_range_parent k) ((B j).piece_range_parent l)
end Poincare4D.ActualOriginalOutsideTubePieces
