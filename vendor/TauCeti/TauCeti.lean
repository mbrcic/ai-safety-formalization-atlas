module

public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
public import TauCeti.Algebra.BigOperators.Ring.Finset
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.Analysis.Calculus.Bilinear
public import TauCeti.Analysis.Calculus.Hadamard
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.NormalForm
public import TauCeti.Analysis.Calculus.ParametricIntegral
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
public import TauCeti.Compat.RnDerivCompProd
public import TauCeti.Compat.StdSimplexTopology
public import TauCeti.Computability.DFAO
public import TauCeti.Computability.Enumeration.Domain
public import TauCeti.Computability.Inseparable
public import TauCeti.Data.EReal.Operations
public import TauCeti.Data.Matrix.DotProduct
public import TauCeti.Geometry.Convex.Cone.Alternative
public import TauCeti.Geometry.Convex.Cone.FiniteDuality
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Moments.Tilted
public import TauCeti.Probability.ProbabilityMassFunction.Finite
public import TauCeti.Probability.ProbabilityMassFunction.Marginal
public import TauCeti.Probability.Quantile
public import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Vendored Tau Ceti modules

The eight modules of `TauCetiProject/TauCeti` that carry the Morse lemma in a
Banach space and its dependency cone. See `PROVENANCE.md` in this directory for
the upstream pin, the two backport edits, and the statement-fidelity audit.
The other modules support `vendor/FormalPapers`, and two of them the abstention theorem
of `AISafetyAtlas.Verification.TheoryAbstention`.

Nothing in the atlas imports this root; a consuming module imports the leaf it
needs. The root exists so that `lake build TauCeti` covers the tree and CI
notices when a Mathlib bump breaks it.
-/
