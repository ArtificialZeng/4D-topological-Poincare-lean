import IdealAssemblyTarget
import IdealStepThreeTarget
import IdealAssembly
import IdealStepOne
import IdealStepTwo
import IdealHoles
import Localization
import NullStarLikeRel
#check Topology.IsQuotientMap
#check IsProperMap
#check Relation.EqvGen
#synth TopologicalSpace (Quot (fun x y : ℝ => x = y))
#check @Poincare4D.IdealDesign.idealAssembly_holds
#check @Poincare4D.IdealDesign.idealStepOne_holds
#check @Poincare4D.IdealDesign.idealHoles_holds
#check @Poincare4D.BingShrinking.nearHomeomorphismRel_of_single_flatFourCell
