from pathlib import Path
w=Path.cwd();r=w.parents[2]/'research/parallel_codex'
old=(r/'proper_morse_slab_crossing/BoundaryMorseHalves.lean').read_text()
header='''import BoundaryMorseHalves

/-! Joint closed-handle separation in the unchanged capped cobordism. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperJointHandles
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts
open ProperMorseSlabCrossing

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P]

'''
helper=old[old.index('private theorem end_handles'):old.index('attribute [local instance]')]
header+=helper+'''attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

'''
for cap,low,space in [('Bottom','bottom','P'),('Top','top','U')]:
 A='{p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}'
 H=f'{low}Half U (closedHandle (D p)) (e p)'
 header+=f'''/-- Full native end data, with its whole box retained inside N. -/
structure {cap}Family (g : CappedCylinder (U:Set P)→ℝ) (f : {space}→ℝ)
    (a b : ℝ) (N : Set (CappedCylinder (U:Set P))) where
  finite : {A}.Finite
  k : {A}→ℕ
  hk : ∀p,k p≤4
  D : (p:{A})→MorseChart 4 (k p) (hk p) (f p.val) fourModel f
  e : {A}→unitInterval
  center : ∀p,(D p).p=p.val
  positive : ∀p,0<(e p:ℝ)
  small : ∀p,(e p:ℝ)<1
  embedding : ∀p,IsClosedEmbedding ({H})
  band : ∀p q,a<g ({H} q) ∧ g ({H} q)<b
  value : ∀p q,g ({H} q)=f (closedHandle (D p) q.1)+(e p:ℝ)*(q.2:ℝ)/2
  zero : ∀p q,{H} (q,0)={low} (U:Set P) (closedHandle (D p) q)
  bent_embedding : ∀p,IsClosedEmbedding ({H} ∘ bentParameters (D p) (e p))
  bent_value : ∀p q,g ({H} (bentParameters (D p) (e p) q))=halfNormalForm (D p) (e p) q
  bent_lower : ∀p q,g ({H} (bentParameters (D p) (e p) q))≤
    f p.val-handleHeight (D p)/2 ↔ ‖(q.1.1:EuclideanSpace ℝ (Fin (k p)))‖=1
  separated : Pairwise (fun p q=>Disjoint (range ({H}))
    (range ({low}Half U (closedHandle (D q)) (e q))))
  in_neighborhood : ∀p q,{H} q∈N

'''
 # Builder exactly existing finite end handles and box existence in N.
 header+=f'''private theorem exists_{low}_family
    (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g)
    (f : {space}→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f) (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hend : range ({low} (U:Set P))⊆N)
'''
 form='(fun z=>f z.val.1+(z.val.2:ℝ))' if low=='bottom' else '(fun z=>if hp:z.val.1∈U then f ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0)'
 header+=f'''    (hform : EqOn g {form} N)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    Nonempty ({cap}Family U g f a b N) := by
  classical
'''
 if low=='top': header+='''  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
'''
 header+=f'''  obtain ⟨hfin,k,hk,D,hD,hd⟩ := end_handles f hf hpf hnd a b ha hb
  have hex (p : {A}) :=
    exists_{low}_half_handle U (closedHandle (D p)) (hD p).2.1.continuous
      (hD p).2.1.injective g hg f N hN hend hform a b (hD p).2.2
  choose e he he1 hemb hband hvalue hzero using hex
  exact ⟨{{
    finite := hfin
    k := k
    hk := hk
    D := D
    e := e
    center := fun p=>(hD p).1
    positive := he
    small := he1
    embedding := hemb
    band := fun p q=>(hband p q).2
    value := hvalue
    zero := hzero
    bent_embedding := fun p=>(hemb p).comp (isClosedEmbedding_bentParameters (D p) (e p) (he p))
    bent_value := fun p q=>(hvalue p _).trans (ProperMorseSlabCrossing.bent_value (D p) (e p) (he p) q)
    bent_lower := fun p q=>by rw [hvalue p _]; exact bent_lower_iff (D p) (e p) (he p) q
    separated := fun p q hpq=>disjoint_{low}_halves U _ _ _ _ (hd hpq)
    in_neighborhood := fun p q=>(hband p q).1 }}⟩

'''
header+='end Poincare4D.ProperJointHandles\n'
(w/'JointHandleSeparation.lean').write_text(header)
