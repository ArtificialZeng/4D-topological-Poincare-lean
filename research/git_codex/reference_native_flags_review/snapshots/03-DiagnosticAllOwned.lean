import DifferentialGeometry.Topology.Homology.Local.ChartTransport
import DifferentialGeometry.Topology.Homology.Local.CompactEuclidean
import DifferentialGeometry.Topology.Homology.Local.Injectivity
import DifferentialGeometry.Topology.Homology.Local.LocalGood
import DifferentialGeometry.Topology.Homology.Local.LocalGoodUnion
import DifferentialGeometry.Topology.Homology.Local.LocalHomology
import DifferentialGeometry.Topology.Homology.Local.PointRestriction
import DifferentialGeometry.Topology.Homology.Local.Radial
import DifferentialGeometry.Topology.Homology.MayerVietoris.MayerVietoris
import DifferentialGeometry.Topology.Homology.MayerVietoris.OpenRelative
import DifferentialGeometry.Topology.Homology.MayerVietoris.Relative
import DifferentialGeometry.Topology.Homology.MayerVietoris.ShortExact
import DifferentialGeometry.Topology.Homology.Naturality
import DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract
import DifferentialGeometry.Topology.Homology.Punctures.DiskExcision
import DifferentialGeometry.Topology.Homology.Punctures.PuncturedAcyclic
import DifferentialGeometry.Topology.Homology.Relative.DeltaIso
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Relative.PairVanishing
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.SingularPair
import DifferentialGeometry.Topology.Homology.SingularSubcomplex
import DifferentialGeometry.Topology.Homology.Spheres.SphereHomology
import DifferentialGeometry.Topology.Homology.Spheres.SphereTopology
import DifferentialGeometry.Topology.Homology.Subdivision.AffineChains
import DifferentialGeometry.Topology.Homology.Subdivision.DiameterBound
import DifferentialGeometry.Topology.Homology.Subdivision.SmallSimplices
import DifferentialGeometry.Topology.Homology.Subdivision.Subdivision
import DifferentialGeometry.Topology.Homology.Support
import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction
import DifferentialGeometry.Topology.Manifold.GeneralPosition.GeneralPosition
import DifferentialGeometry.Topology.Manifold.GeneralPosition.PushOff
import DifferentialGeometry.Topology.Morse.Defs
import DifferentialGeometry.Topology.Morse.Strip.Defs
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Semi
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Algebra.Homology.CommSq
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ExactSequence
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexKernels
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ImageToKernel
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Retract
import Mathlib.Algebra.Homology.ShortComplex.RightHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.MooreComplex
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.DeltaZeroIter
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialObject.DeltaZeroIter
import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
import Mathlib.AlgebraicTopology.SimplicialObject.Op
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.CompStructTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism
import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
import Mathlib.AlgebraicTopology.SimplicialSet.Simplices
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.MultiequalizerPullback
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
import Mathlib.CategoryTheory.Limits.Skeleton
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Unit
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Concrete
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Subfunctor.OfSection
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.MonoOver
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.CategoryTheory.Types.Set
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Order.Category.FinPartOrd
import Mathlib.Order.Category.Lat
import Mathlib.Order.Category.LinOrd
import Mathlib.Order.Category.NonemptyFinLinOrd
import Mathlib.Order.Category.PartOrd
import Mathlib.Order.Category.Preord
import Mathlib.Order.CompleteLattice.MulticoequalizerDiagram
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Order.Fin.Finset
import Mathlib.Order.Fin.InsertNth
import Mathlib.Order.Fin.Prod
import Mathlib.Order.Fin.SuccAboveOrderIso
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Category.TopCat.ULift
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Homotopy.TopCat.Basic
import Mathlib.Topology.Homotopy.TopCat.Path
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.Rolle
import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`DifferentialGeometry.Topology.Homology.Local.ChartTransport, `DifferentialGeometry.Topology.Homology.Local.CompactEuclidean, `DifferentialGeometry.Topology.Homology.Local.Injectivity, `DifferentialGeometry.Topology.Homology.Local.LocalGood, `DifferentialGeometry.Topology.Homology.Local.LocalGoodUnion, `DifferentialGeometry.Topology.Homology.Local.LocalHomology, `DifferentialGeometry.Topology.Homology.Local.PointRestriction, `DifferentialGeometry.Topology.Homology.Local.Radial, `DifferentialGeometry.Topology.Homology.MayerVietoris.MayerVietoris, `DifferentialGeometry.Topology.Homology.MayerVietoris.OpenRelative, `DifferentialGeometry.Topology.Homology.MayerVietoris.Relative, `DifferentialGeometry.Topology.Homology.MayerVietoris.ShortExact, `DifferentialGeometry.Topology.Homology.Naturality, `DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract, `DifferentialGeometry.Topology.Homology.Punctures.DiskExcision, `DifferentialGeometry.Topology.Homology.Punctures.PuncturedAcyclic, `DifferentialGeometry.Topology.Homology.Relative.DeltaIso, `DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance, `DifferentialGeometry.Topology.Homology.Relative.PairVanishing, `DifferentialGeometry.Topology.Homology.Relative.SingularExcision, `DifferentialGeometry.Topology.Homology.SingularPair, `DifferentialGeometry.Topology.Homology.SingularSubcomplex, `DifferentialGeometry.Topology.Homology.Spheres.SphereHomology, `DifferentialGeometry.Topology.Homology.Spheres.SphereTopology, `DifferentialGeometry.Topology.Homology.Subdivision.AffineChains, `DifferentialGeometry.Topology.Homology.Subdivision.DiameterBound, `DifferentialGeometry.Topology.Homology.Subdivision.SmallSimplices, `DifferentialGeometry.Topology.Homology.Subdivision.Subdivision, `DifferentialGeometry.Topology.Homology.Support, `DifferentialGeometry.Topology.Manifold.ChartDisk.Construction, `DifferentialGeometry.Topology.Manifold.GeneralPosition.GeneralPosition, `DifferentialGeometry.Topology.Manifold.GeneralPosition.PushOff, `DifferentialGeometry.Topology.Morse.Defs, `DifferentialGeometry.Topology.Morse.Strip.Defs, `Mathlib.Algebra.Category.Grp.Abelian, `Mathlib.Algebra.Category.Grp.Colimits, `Mathlib.Algebra.Category.Grp.EpiMono, `Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup, `Mathlib.Algebra.Category.Grp.Kernels, `Mathlib.Algebra.Category.Grp.ZModuleEquivalence, `Mathlib.Algebra.Category.ModuleCat.Abelian, `Mathlib.Algebra.Category.ModuleCat.Basic, `Mathlib.Algebra.Category.ModuleCat.Colimits, `Mathlib.Algebra.Category.ModuleCat.EpiMono, `Mathlib.Algebra.Category.ModuleCat.Kernels, `Mathlib.Algebra.Category.ModuleCat.Limits, `Mathlib.Algebra.Category.ModuleCat.Products, `Mathlib.Algebra.Category.ModuleCat.Semi, `Mathlib.Algebra.Colimit.DirectLimit, `Mathlib.Algebra.Colimit.Module, `Mathlib.Algebra.Group.Ext, `Mathlib.Algebra.Homology.Additive, `Mathlib.Algebra.Homology.AlternatingConst, `Mathlib.Algebra.Homology.CommSq, `Mathlib.Algebra.Homology.ComplexShape, `Mathlib.Algebra.Homology.ConcreteCategory, `Mathlib.Algebra.Homology.ExactSequence, `Mathlib.Algebra.Homology.HomologicalComplex, `Mathlib.Algebra.Homology.HomologicalComplexAbelian, `Mathlib.Algebra.Homology.HomologicalComplexKernels, `Mathlib.Algebra.Homology.HomologicalComplexLimits, `Mathlib.Algebra.Homology.HomologySequence, `Mathlib.Algebra.Homology.HomologySequenceLemmas, `Mathlib.Algebra.Homology.Homotopy, `Mathlib.Algebra.Homology.ImageToKernel, `Mathlib.Algebra.Homology.Linear, `Mathlib.Algebra.Homology.QuasiIso, `Mathlib.Algebra.Homology.ShortComplex.Ab, `Mathlib.Algebra.Homology.ShortComplex.Abelian, `Mathlib.Algebra.Homology.ShortComplex.Basic, `Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory, `Mathlib.Algebra.Homology.ShortComplex.Exact, `Mathlib.Algebra.Homology.ShortComplex.ExactFunctor, `Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex, `Mathlib.Algebra.Homology.ShortComplex.Homology, `Mathlib.Algebra.Homology.ShortComplex.LeftHomology, `Mathlib.Algebra.Homology.ShortComplex.Limits, `Mathlib.Algebra.Homology.ShortComplex.ModuleCat, `Mathlib.Algebra.Homology.ShortComplex.Preadditive, `Mathlib.Algebra.Homology.ShortComplex.PreservesHomology, `Mathlib.Algebra.Homology.ShortComplex.QuasiIso, `Mathlib.Algebra.Homology.ShortComplex.Retract, `Mathlib.Algebra.Homology.ShortComplex.RightHomology, `Mathlib.Algebra.Homology.ShortComplex.ShortExact, `Mathlib.Algebra.Homology.ShortComplex.SnakeLemma, `Mathlib.Algebra.Homology.Single, `Mathlib.Algebra.Module.LinearMap.Rat, `Mathlib.AlgebraicTopology.AlternatingFaceMapComplex, `Mathlib.AlgebraicTopology.CechNerve, `Mathlib.AlgebraicTopology.ExtraDegeneracy, `Mathlib.AlgebraicTopology.MooreComplex, `Mathlib.AlgebraicTopology.SimplexCategory.Basic, `Mathlib.AlgebraicTopology.SimplexCategory.Defs, `Mathlib.AlgebraicTopology.SimplexCategory.DeltaZeroIter, `Mathlib.AlgebraicTopology.SimplexCategory.Rev, `Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne, `Mathlib.AlgebraicTopology.SimplexCategory.Truncated, `Mathlib.AlgebraicTopology.SimplicialObject.Basic, `Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy, `Mathlib.AlgebraicTopology.SimplicialObject.DeltaZeroIter, `Mathlib.AlgebraicTopology.SimplicialObject.Homotopy, `Mathlib.AlgebraicTopology.SimplicialObject.Op, `Mathlib.AlgebraicTopology.SimplicialSet.Basic, `Mathlib.AlgebraicTopology.SimplicialSet.CompStruct, `Mathlib.AlgebraicTopology.SimplicialSet.CompStructTruncated, `Mathlib.AlgebraicTopology.SimplicialSet.Degenerate, `Mathlib.AlgebraicTopology.SimplicialSet.Dimension, `Mathlib.AlgebraicTopology.SimplicialSet.Finite, `Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic, `Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero, `Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance, `Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative, `Mathlib.AlgebraicTopology.SimplicialSet.Homotopy, `Mathlib.AlgebraicTopology.SimplicialSet.Monoidal, `Mathlib.AlgebraicTopology.SimplicialSet.Nerve, `Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate, `Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices, `Mathlib.AlgebraicTopology.SimplicialSet.Nonempty, `Mathlib.AlgebraicTopology.SimplicialSet.Op, `Mathlib.AlgebraicTopology.SimplicialSet.PiZero, `Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex, `Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne, `Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism, `Mathlib.AlgebraicTopology.SimplicialSet.SSetPair, `Mathlib.AlgebraicTopology.SimplicialSet.Simplices, `Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex, `Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne, `Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex, `Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits, `Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp, `Mathlib.AlgebraicTopology.SimplicialSet.TopAdj, `Mathlib.AlgebraicTopology.SingularHomology.Basic, `Mathlib.AlgebraicTopology.SingularHomology.HomologyZero, `Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance, `Mathlib.AlgebraicTopology.SingularSet, `Mathlib.AlgebraicTopology.TopologicalSimplex, `Mathlib.Analysis.Analytic.IsolatedZeros, `Mathlib.Analysis.Analytic.Uniqueness, `Mathlib.Analysis.Calculus.BumpFunction.Basic, `Mathlib.Analysis.Calculus.DSlope, `Mathlib.Analysis.Calculus.Deriv.MeanValue, `Mathlib.Analysis.Calculus.Deriv.Polynomial, `Mathlib.Analysis.Calculus.LocalExtr.Rolle, `Mathlib.Analysis.SpecialFunctions.PolynomialExp, `Mathlib.Analysis.SpecialFunctions.SmoothTransition, `Mathlib.CategoryTheory.Abelian.Basic, `Mathlib.CategoryTheory.Abelian.CommSq, `Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four, `Mathlib.CategoryTheory.Abelian.Exact, `Mathlib.CategoryTheory.Abelian.Images, `Mathlib.CategoryTheory.Abelian.NonPreadditive, `Mathlib.CategoryTheory.Abelian.Opposite, `Mathlib.CategoryTheory.Abelian.Refinements, `Mathlib.CategoryTheory.Adjunction.Comma, `Mathlib.CategoryTheory.Adjunction.Reflective, `Mathlib.CategoryTheory.Adjunction.Restrict, `Mathlib.CategoryTheory.Adjunction.Whiskering, `Mathlib.CategoryTheory.Category.GaloisConnection, `Mathlib.CategoryTheory.Comma.Presheaf.Basic, `Mathlib.CategoryTheory.Comma.StructuredArrow.Functor, `Mathlib.CategoryTheory.ComposableArrows.Basic, `Mathlib.CategoryTheory.ConcreteCategory.EpiMono, `Mathlib.CategoryTheory.FintypeCat, `Mathlib.CategoryTheory.Functor.KanExtension.Adjunction, `Mathlib.CategoryTheory.Functor.KanExtension.Basic, `Mathlib.CategoryTheory.Functor.KanExtension.Pointwise, `Mathlib.CategoryTheory.GradedObject, `Mathlib.CategoryTheory.Idempotents.Basic, `Mathlib.CategoryTheory.Idempotents.FunctorCategories, `Mathlib.CategoryTheory.Idempotents.Karoubi, `Mathlib.CategoryTheory.Limits.Comma, `Mathlib.CategoryTheory.Limits.ConeCategory, `Mathlib.CategoryTheory.Limits.Constructions.EpiMono, `Mathlib.CategoryTheory.Limits.Constructions.Equalizers, `Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts, `Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers, `Mathlib.CategoryTheory.Limits.Constructions.Pullbacks, `Mathlib.CategoryTheory.Limits.ExactFunctor, `Mathlib.CategoryTheory.Limits.FullSubcategory, `Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono, `Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels, `Mathlib.CategoryTheory.Limits.MonoCoprod, `Mathlib.CategoryTheory.Limits.Over, `Mathlib.CategoryTheory.Limits.Presentation, `Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite, `Mathlib.CategoryTheory.Limits.Preserves.Finite, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer, `Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products, `Mathlib.CategoryTheory.Limits.Preserves.SigmaConst, `Mathlib.CategoryTheory.Limits.Presheaf, `Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts, `Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison, `Mathlib.CategoryTheory.Limits.Shapes.Biproducts, `Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory, `Mathlib.CategoryTheory.Limits.Shapes.Equivalence, `Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts, `Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer, `Mathlib.CategoryTheory.Limits.Shapes.MultiequalizerPullback, `Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic, `Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers, `Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels, `Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer, `Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer, `Mathlib.CategoryTheory.Limits.Skeleton, `Mathlib.CategoryTheory.Limits.Types.Coproducts, `Mathlib.CategoryTheory.Limits.Types.Multicoequalizer, `Mathlib.CategoryTheory.Limits.Types.Pullbacks, `Mathlib.CategoryTheory.Limits.Unit, `Mathlib.CategoryTheory.Linear.Basic, `Mathlib.CategoryTheory.Linear.LinearFunctor, `Mathlib.CategoryTheory.Monoidal.Braided.Basic, `Mathlib.CategoryTheory.Monoidal.Cartesian.Basic, `Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory, `Mathlib.CategoryTheory.Monoidal.Discrete, `Mathlib.CategoryTheory.Monoidal.End, `Mathlib.CategoryTheory.Monoidal.FunctorCategory, `Mathlib.CategoryTheory.Monoidal.NaturalTransformation, `Mathlib.CategoryTheory.Monoidal.Opposite, `Mathlib.CategoryTheory.Monoidal.Types.Basic, `Mathlib.CategoryTheory.MorphismProperty.Comma, `Mathlib.CategoryTheory.MorphismProperty.Concrete, `Mathlib.CategoryTheory.MorphismProperty.Retract, `Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape, `Mathlib.CategoryTheory.ObjectProperty.ContainsZero, `Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape, `Mathlib.CategoryTheory.ObjectProperty.Retract, `Mathlib.CategoryTheory.Preadditive.AdditiveFunctor, `Mathlib.CategoryTheory.Preadditive.Biproducts, `Mathlib.CategoryTheory.Preadditive.FunctorCategory, `Mathlib.CategoryTheory.Preadditive.Injective.Basic, `Mathlib.CategoryTheory.Preadditive.LeftExact, `Mathlib.CategoryTheory.Preadditive.Opposite, `Mathlib.CategoryTheory.Preadditive.Projective.Basic, `Mathlib.CategoryTheory.Shift.Basic, `Mathlib.CategoryTheory.Subfunctor.Basic, `Mathlib.CategoryTheory.Subfunctor.Image, `Mathlib.CategoryTheory.Subfunctor.OfSection, `Mathlib.CategoryTheory.Subobject.Basic, `Mathlib.CategoryTheory.Subobject.FactorThru, `Mathlib.CategoryTheory.Subobject.Lattice, `Mathlib.CategoryTheory.Subobject.Limits, `Mathlib.CategoryTheory.Subobject.MonoOver, `Mathlib.CategoryTheory.Subobject.WellPowered, `Mathlib.CategoryTheory.Types.Set, `Mathlib.CategoryTheory.WithTerminal.Basic, `Mathlib.CategoryTheory.WithTerminal.Cone, `Mathlib.LinearAlgebra.QuadraticForm.Basic, `Mathlib.LinearAlgebra.QuadraticForm.Isometry, `Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv, `Mathlib.LinearAlgebra.QuadraticForm.Radical, `Mathlib.LinearAlgebra.QuadraticForm.Signature, `Mathlib.LinearAlgebra.Quotient.Bilinear, `Mathlib.Order.Category.FinPartOrd, `Mathlib.Order.Category.Lat, `Mathlib.Order.Category.LinOrd, `Mathlib.Order.Category.NonemptyFinLinOrd, `Mathlib.Order.Category.PartOrd, `Mathlib.Order.Category.Preord, `Mathlib.Order.CompleteLattice.MulticoequalizerDiagram, `Mathlib.Order.DirectedInverseSystem, `Mathlib.Order.Fin.Finset, `Mathlib.Order.Fin.InsertNth, `Mathlib.Order.Fin.Prod, `Mathlib.Order.Fin.SuccAboveOrderIso, `Mathlib.Topology.Category.TopCat.Monoidal, `Mathlib.Topology.Category.TopCat.ULift, `Mathlib.Topology.ExtendFrom, `Mathlib.Topology.Homotopy.TopCat.Basic, `Mathlib.Topology.Homotopy.TopCat.Path, `Mathlib.Topology.Homotopy.TopCat.ToSSet, `Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy, `Mathlib.Topology.Order.ExtendFrom, `Mathlib.Topology.Order.Rolle]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let mut count := 0
 let mut rejected : Nat := 0
 let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
 for idx in [:env.header.moduleNames.size] do
  let owner := env.header.moduleNames[idx]!
  if targets.contains owner then
   let data := env.header.moduleData[idx]!
   for ci in data.constants do
    let n := ci.name
    if let some (previousOwner, previous) := seen[n]? then
     let exactInfo := previous == ci
     let exactRawType := reprStr previous.type == reprStr ci.type
     let exactRawValue := reprStr (previous.value? true) == reprStr (ci.value? true)
     liftIO <| IO.println s!"DUPLICATE\t{n}\t{previousOwner}\t{owner}\t{exactInfo}\t{exactRawType}\t{exactRawValue}"
     unless exactInfo && exactRawType && exactRawValue do
      rejected := rejected + 1
    else
     seen := seen.insert n (owner, ci)
    let impl := Lean.Compiler.getImplementedBy? env n
    let axs ← collectAxioms n
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{impl}\t{axs.toList}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || impl.isSome then
     liftIO <| IO.println s!"REJECTED_SAFETY\t{owner}\t{n}"
     rejected := rejected + 1
    unless axs.all allowed.contains do
     liftIO <| IO.println s!"REJECTED_AXIOMS\t{owner}\t{n}\t{axs.toList}"
     rejected := rejected + 1
    count := count + 1
 liftIO <| IO.println s!"AUDIT_RESULT\t{count}\t{rejected}"
 if rejected != 0 then throwError "Strict native safety audit rejected {rejected} stored declarations"
