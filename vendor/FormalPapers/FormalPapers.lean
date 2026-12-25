module

public import FormalPapers.AdviserSignals
public import FormalPapers.Agreement
public import FormalPapers.KarlinRubin
public import FormalPapers.NeymanPearsonUnique
public import FormalPapers.PersuasionEnvelope
public import FormalPapers.RewardHypothesisConverse
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Compat.AffineMapMk
public import PaperLib.Compat.ArrowWalk
public import PaperLib.Compat.BinaryPinsker
public import PaperLib.Compat.EfronStein
public import PaperLib.Compat.FinsuppMapDomain
public import PaperLib.Compat.FullSimplex
public import PaperLib.Compat.KernelPMF
public import PaperLib.Compat.KullbackLeibler
public import PaperLib.Compat.MatrixMeasurable
public import PaperLib.Compat.StrongConvexTangent
public import PaperLib.Compat.TotalVariation
public import PaperLib.Compat.WishartSupport
public import PaperLib.Computability.Automata.Buchi
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.ChannelCapacity.Converse
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.Logic.Temporal.BuchiTranslation
public import PaperLib.Logic.Temporal.Monitorability
public import PaperLib.Logic.Temporal.Syntax
public import PaperLib.Optimization.GameTheory.BayesianPersuasion
public import PaperLib.Optimization.GameTheory.VonNeumannMorgenstern
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Order.Extension.LexicographicRefinement
public import PaperLib.Order.Extension.PreferenceContour
public import PaperLib.Probability.Decision.AumannAgreement
public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Probability.PopoviciuVariance
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.RandomMatrixUniversality.BBP.ConfluentVandermonde
public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalJacobian
public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalMoments
public import PaperLib.Probability.RandomMatrixUniversality.BBP.TridiagonalSpectral
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartBidiagonal
public import PaperLib.Statistics.InferentialModel.Calibration
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2212_10420.AverageReward
public import Papers.arxiv_2212_10420.ConstructiveAlgorithm
public import Papers.arxiv_2212_10420.Counterexamples
public import Papers.arxiv_2212_10420.Foundations
public import Papers.arxiv_2212_10420.MarkovReward
public import Papers.arxiv_2212_10420.SequentialConsistency
public import Papers.arxiv_2212_10420.Shakerinava
public import Papers.arxiv_2212_10420.VNMUtility
public import Papers.arxiv_2501_19105.BregmanGeometry
public import Papers.arxiv_2501_19105.BregmanMisfitGain
public import Papers.arxiv_2501_19105.Defs
public import Papers.arxiv_2501_19105.JensenGap
public import Papers.arxiv_2501_19105.MultiClassKL
public import Papers.arxiv_2501_19105.NonConvexMisfitGain
public import Papers.arxiv_2602_18297.ApproximateMonitors
public import Papers.arxiv_2602_18297.Defs
public import Papers.arxiv_2602_18297.GapBounds
public import Papers.arxiv_2602_18297.InfoNCEVariance
public import Papers.arxiv_2602_18297.NecessaryConditions
public import Papers.arxiv_2602_18297.ObjectivesAndInfoNCE
public import Papers.arxiv_2602_18297.RefinementMonitorability
public import Papers.arxiv_2602_18297.TwoChannelActivation
public import Papers.arxiv_2602_18297.VInformationAndFano
public import Papers.arxiv_2606_15563.CascadeErratum
public import Papers.arxiv_2606_15563.DelegationCapacity
public import Papers.arxiv_2606_15563.DelegationCascade
public import Papers.arxiv_2606_15563.DelegationCutSet
public import Papers.arxiv_2606_15563.DelegationGraphs
public import Papers.arxiv_2606_15563.ProcessEntropyAndAutonomy
public import Papers.arxiv_2606_15563.ReturnOperator
public import Papers.arxiv_2606_15563.SerialChannels
public import Papers.arxiv_2606_15563.WaterFilling
public import Papers.arxiv_2606_22226.Defs
public import Papers.arxiv_2606_22226.ProductStability
public import Papers.arxiv_2606_22226.SixBitLowerBound
public import Papers.arxiv_2606_22226.UniversalBound

/-!
# FormalPapers

A pinned subset of `google-deepmind/formal-papers` and its library PaperLib, back-ported to this
repository's toolchain, and six files written here under `FormalPapers/`: `AdviserSignals`,
`Agreement`, `KarlinRubin`, `NeymanPearsonUnique`, `PersuasionEnvelope` and
`RewardHypothesisConverse`.
`PROVENANCE.md` beside this file records the revisions, the changes and what was checked.
-/
