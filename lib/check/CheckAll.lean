/- This file prints the axioms of every final theorem of the library but those of the Linnik paper's certificates,
which `CheckLinnik.lean` prints (they are opt-in), those of the zeta23 layer (`CheckZeta23.lean`) and those of
`lib/dh` (`CheckDH.lean`). It is not built by default. Every line it prints must be
`[propext, Classical.choice, Quot.sound]`, a subset of them, or none. -/
import PrimeNumberTheoremAnd.Consequences
import PNTKV
import KaiserKV
import TwinKV
import DetectEM
import WeilIndexInfinite
import StripConv
import PhiDExp
import LogDerivDisc
import HalfPlanePNT
import BohrKV
import HalfPlaneFinal
import PsiExponent
import HalfPlaneLindelof
import SmoothPerron
import MertensExponent
import LagariasCriterion
import BallRate
import BallSampling
import BallDensity
import BallCutoff
import BallSharp
import BallSilent
import BallUpperEta
import BallGap
import BallPivot
import PivotSharp
import BallSlopeLattice
import OrbitWindow
import BallLoud
import BallLow
import HalfPlaneJoinsPNT
import DivisorExponent
import ChiPNT
import PNTProgressions
import ChiUniform
import Littlewood
import LeastNonresidue
import SquarefreeCount
import D2GS
import D2Prim
import D2Tail
import D2Hcount
import MomentConv
import RandModel
import ModelMoments
import ModelTrunc
import QuantMoments
import D2Dist
import NoAtoms
import D2Density
import D2Hdist
import WeilChiK1
import WeilChiPos
import D2Parity
import D2Good
import WeilChiB
import WeilChiZ
import WeilChiZB
import CAClosed
import ExplicitSmooth
import ExplicitConstants
import QuadRing
import QuadSplit
import QuadKronecker
import QuadClassNumber
import PNTMertens
import LittlewoodSharp
import ClassNumberSharp
import ClassNumberOne
import Subconvexity
import SubconvexityCrit
import InghamDetect
import InghamDensity
import LinnikChar
import LinnikDeduction
import LinnikHybrid
import LinnikDetect
import LinnikDensity
import LinnikHalf
import LinnikFE
import LinnikLindelof
import LinnikSubconvex
import MertensChi
import ShortCharSums
import LeastPrimitiveRoot
import LucasWitness
import CyclotomicFrobenius
import MillerTest
import LinnikAFE
import LinnikFourth
import LinnikIngham
import LinnikPower
import LinnikOffDiag
import LinnikHuxley
import LinnikGammaRatio
import LinnikReflect
import LinnikWeighted
import LinnikDual
import LinnikBuckets
import LinnikLargeValues
import LinnikTwelveBins
import LinnikTwelveSizes
import LinnikTwelve
import LinnikMoment
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import LinnikPoints
import SieveSmooth
import LinnikStep
import SieveLemma1
import SieveWeight
import SieveTypeII
import SieveRoute
import SieveCert
import SieveRough
import SieveSep
import SieveFamily
import SieveTypeIB
import SieveSpline
import SieveTypeIBWide
import SieveTypeIBPairWide
import SieveTypeIBSumWide
import SieveTypeIBAsymWide
import SieveBrun
import SieveCount
import SieveRanges
import SieveRangeSum
import SieveGap
import SieveFillTree
import SieveFill
import SieveFillComp
import SieveAdFillDefs
import SieveAdFill
import SieveAdFillSearchDefs
import SieveLeaf
import SieveTree
import SieveDyadic
import SieveTypeIIU
import SieveRoughTuple
import SieveTypeIIR
import SieveDiff
import SieveStops1
import SieveCmp
import SieveStops2
import SieveProp6
import SieveChain
import SieveDecomp
import SieveLeaves
import SieveQ
import SieveDrop
import SieveMain
import LinnikCGL
import LinnikHuxStep
import SieveTypeIIGen
import LinnikInghamC
import SieveCurveGlue
import LinnikWeyl
import LinnikHuxStepY
import LinnikStairs7
import SieveHMBin
import SieveHMBins
import SieveTwoBins
import SieveTwoPieces
import SieveTwoTypeII
import SieveTwoTypeII4
import SieveResMoment
import SieveResBins
import SieveResZone
import SieveResCount
import SieveResLV
import SieveResTypeII
import SieveUnwLo
import SieveResChain
import SieveResFull
import SieveResTest
import SieveResLVTest
import SieveResTight
import SieveResCorner
import SieveResTermG
import SieveResCofG
import SieveAdFrozResG
import SieveAdFrozResCofG
import SieveResTestYDefs
import SieveAdResYDefs
import SieveAdResY
import SieveAdFrozResY
import SieveAdFrozResYTree
import SieveAdCutDefs
import SieveAdCut
import SieveResTerm
import SieveAdRes
import SieveAdFrozRes
import SieveAdFrozResTree
import SieveResCof
import SieveAdResCof
import SieveAdFrozResCof
import SieveAdResH
import SieveAdResYH
import SieveLeafZone
import SieveLeafTwo
import SieveLeafSplit
import SieveTwoP6E
import SieveTwoCompE
import SieveLeafZoneX
import SieveFillCompE
import SieveTwoZone
import SieveCurveHx
import SieveTwoZone7D
import SieveFamilyGen
import SieveFamilyTwo
import SieveUnwGen
import SieveUnwTwo
import SieveTwoCross
import SieveTwoTuples
import SieveTwoChain
import SieveTwoP6
import SieveTwoTerm
import SieveP6LeavesWide
import SieveTwoComp
import SieveAdDefs
import SieveAdTree
import SieveAdSpec
import SieveAdTwoDefs
import SieveAdTwo
import SieveAdSearchDefs
import SieveAdSearch
import SieveAdFilt
import SieveAdRevDefs
import SieveAdSearchG
import SieveAdRevCount
import SieveAdRev
import SieveAdRevFam
import SieveAdRevLemma
import SieveAdRevInj
import SieveAdRevSum
import SieveAdRevSearch
import SieveAdFroz
import SieveAdFrozTree
import SieveAdFlip
import SieveAdFlipSum
import SieveAdSort
import SieveAdCoreDefs
import SieveAdFillCore
import SieveAdFamSet
import SieveAdFamCore
import SieveAdFrozP
import SieveAdFrozJ
import SieveAdFrozRole
import SieveAdFullDefs
import SieveAdFull
import SieveAdFrozI
import SieveAdFrozDefs
import SieveAdFrozTests
import SieveAdFlipDefs
import SieveAdFlipSearch
import SieveAdFlipPos
import SieveAdFastDefs
import SieveAdFast
import SieveAdDirDefs
import SieveAdDir
import LinnikCGLLV
import LinnikCGLStep
import LinnikCGLMat
import LinnikCGLS23
import LinnikCGLMellin
import LinnikCGLReflect
import LinnikCGLPair
import LinnikCGLFrob
import LinnikCGLS2
import LinnikCGLFourier
import LinnikCGLPoisson
import LinnikCGLTrace
import LinnikCGLDiag
import LinnikCGLTrunc
import LinnikCGLProd
import LinnikCGLRFact
import LinnikCGLRam
import LinnikCGLP71
import LinnikCGLSym
import LinnikCGLRt
import LinnikCGLP72
import LinnikCGLMom
import LinnikCGLMom4
import LinnikCGLCS
import LinnikCGLJ
import LinnikCGLFb
import LinnikCGLPhi
import LinnikCGLDecay
import LinnikCGLBlock
import LinnikCGL112
import LinnikCGLLoc
import LinnikCGLL105
import LinnikCGLT101
import LinnikCGLL107
import LinnikCGLSep
import LinnikCGLL109
import LinnikCGLL1010
import LinnikCGLCase
import LinnikCGLEps
import LinnikCGLS3
import LinnikCGLG
import LinnikCGLPois8
import LinnikCGLCount
import LinnikCGLAsum
import LinnikCGLNsum
import LinnikCGLN0
import LinnikCGLCov
import LinnikCGLSig2
import LinnikCGLFtil
import LinnikCGLJtil
import LinnikCGLTail
import LinnikCGLL82
import LinnikCGLConst
import LinnikCGLForm
import LinnikCGLFtilP
import LinnikCGLP81
import LinnikCGLHBPos
import LinnikCGLHBLen
import LinnikCGLRefl0
import LinnikCGLHBRefl
import LinnikCGLHBIter
import LinnikCGLHB101
import LinnikCGLDensity
import LinnikCGLContinuation
import SieveMain2
import LinnikCGLSteps
import SieveCurve7D
import SieveBox
import SieveAdCount
import LinnikG7
import LinnikGRH
import LinnikAlmostAll
import ShortPrimesHalfPlane
import LinnikWeylBridge
import ZetaHuxley
import AlmostAllPrimes
import ZetaGMDensity
import BohrLandauCore
import ShortSieveThree
import ShortSieveCertDrop2
import ShortSieveCertCheck
import ShortSieve525
import SmallPrimes
import ClassNumberBound
import Madelung
import LatticeCount
import AngularResidue
import LocalTeeth
import HasseEisenstein
import ManinHasse
import ManinLattice
import WeilFF
import PurityTest
import BallKernel
import ManinFrobenius
import BallLattice
import BallCurve
import ZerosInfinite
import ZerosDense
import BallHadamard
import BallPsi
import BallFlat
import BallWeil
import BallUnitary
import PurityRational
import PurityPsi
import PurityQuaternion
import PurityTwins
import PurityLadder
import HodgeCounting
import JacobiFourSquares
import TwoVariableZeta
import TwoVariableZetaPurity
import TwoVariableZetaTwo
import EpsteinHexagonal
import EpsteinTwo
import EpsteinSeven
import EpsteinFlat
import XiReflection
import WengRankTwo
import PavlovFaddeev
import ModEisenstein
import ModContinuation
import ModFD
import ModFourier
import ModTruncation
import ModMaassSelberg
import ModLaplacian
import ModKronecker
import ModMasser
import ModLaxPhillips
import ModWavePackets
import PaleyGap
import XiReflectionBand
import SquaresCongruences
import RamanujanCongruences
import CubicBinomial
import RamanujanFamilies
import FermatCubicCount
import FourSquareTeeth
import FourSquareResidue
import SiegelFour
import JacobiEightSquares
import TwoVariableZetaEight
import ArakelovRiemannRoch
import EightSquareResidue
import BallSlice
import LonelyPrimes
import LonelyJoins
import BohrTorus
import LSeriesLandau
import HalfPlaneJoinsChar
import KubotaEnergy
import EulerGammaBinet
import WindowForm
import PoleRelax
import PrimeRelax
import PrimeRelax3
import ParityRelax
import ParityCert
import CertInstances
import ShellSchur
import WeilCert
import WeilTail
import WeilTailB
import WeilZhuRed
import WeilPlanch
import WeilModes
import WeilFourier
import WeilArch
import WeilHead
import WeilConst
import DigammaStirling
import CmBessel
import CmGlob
import CmWD
import CmMomProof
import CmAsm
import CmFinA
import CmEncP
import WeilOddPos
import WeilCoer
import LegSpan
import WeilCont
import WeilGen
import GsGap
import GsFourier
import GsTail
import GsUpper
import OddMargin2
import GsMain
import V3Gen
import ParityGround
import WindowGRH
import ZetaFrame
import EuclidLattice
import HermitianLattice
import FrameAtPlace
import KLattice
import FrameRescale
import HermClasses
import WeylFock
import CMHost
import HermForms
import ForcedOrders
import PeriodTarget
import ThetaChain
import SharpBound
import SharpChain
import ThetaNorm
import ThetaVol
import RowSpace
import SharpInputs
import HermFinite
import WeylSpan
import SharpPiecesProved
import HermFormsLattice
import FormSlope
import SlopeIndex
import SlopeV
import AuxPrimes
import HermFree
import KLatticeVolume
import WeylZForm
import WeylDet
import StdSlope
import LatticePseudo
import DeltaVolume
import FormSlopeExact
import SlopeFExact
import RelationFree
import PairSetting
import DesignScale
import DesignTops
import DesignHC
import DesignPrimes
import SharpAdm
import SharpParams
import CoeffField
import QuadSub
import SharpCores
import InertModel
import SelectionLemma
import TraceSlope
import BranchConst
import SharpInterlace
import SlopeSingle
import ChainCanon
import LocalLattice
import ChainLocal
import ChainHeis
import ChainField
import SharpChainU
import SharpNI
import CMFormalInert
import CMThetaOne
import WeylSandwich
import CMFormalGroup
import LocalRank
import FockNorm
import WeylCount
import PadicUnits
import EllipticAdd
import EllipticLegendre
import EllipticDivisor
import EllipticSigma
import CMThetaJets
import CMFormalBiadd
import RowsLattice
import LetterFock
import GlRep
import IsoProjectors
import TwistedDegree
import PathBasis
import GenIndex
import LocalOrbit
import SymbolData
import ChainData
import FormMuMax
import SharpTarget
import SharpFrame
import GainCert
import GainConsts
import DesignOrbits
import SharpRangeCert
import SourceMuMax
import PathSpan
import PathStraighten
import TwistSlope
import TwistPair
import SourceMuMaxTw
import SharpMuMaxProof
import CMFormalGauss
import CMEquiv
import UnramFrobLift
import EllipticDivPoly
import TorsionInt
import GqAdd
import TorsTransl
import CMTorsion
import MvTay
import ThetaHeis
import ThetaCompare
import HermGS
import FormalQuad
import HClass
import ThetaGauss
import FirstMeans
import FirstAssembly
import OffTop
import SourceKeys
import SourceCore
import SourceOneSided
import GainExponents
import GainOrbit
import GainAsk
import GainSums
import GainLoss
import GainLoss2
import GainErrors
import GainCount
import DesignTiles
import ProdWeights
import TileProb
import TopsSelect
import DesignG2
import TwistWeights
import CapStates
import CapacityWeights
import CapacityTop
import CapacitySpan
import FlatDimPf
import FirstCloudBase
import FirstCloudCount
import FirstCloudEdge
import FirstCloudPair
import FirstCloudDim
import FirstCloud
import HarmDecomp
import TwoLetter
import HarmSplitPf
import WeylDimPf
import HwSatPf
import JetMinor
import KernelCount
import LocalKernels
import HeckeTheta
import ZetaThin
import ZetaPair
import SixTerm
import RHJoinsLinnik
import RHHarvest
import BallWindowBridge
import BallBalance
import RHJoinsBall
import SMAnchor
import SMAnchorLimits
import SMAnchorMatter
import SMAnchorGrids
#print axioms Landau.zeroFree_of_growth
#print axioms Landau.logDerivBnd_of_growth
#print axioms Landau.rung3_of_growth
#print axioms KVBridge.polylogGrowth_kv
#print axioms KVBridge.polylogGrowth_sharp
#print axioms KVBridge.zeroFree_kv
#print axioms KVBridge.rung3_kv
#print axioms LandauKV.zeroFree_KV
#print axioms LogDerivKV.logDerivBnd_KV
#print axioms MediumPNTW.GenPNTW
#print axioms MediumPNTW.GenPNTW'
#print axioms MediumPNTW.GenPNTWNoEps
#print axioms PNTKV.PNT_KV
#print axioms KaiserKV.lam_prefactor_KV
#print axioms TwinLandau.Q_ge_of_rates
#print axioms TwinKV.twins_lower_KV
#print axioms TwinKV.twins_lower_KV'
#print axioms TwinKV.twins_lower_cut
#print axioms TwinKV.twins_lower_KV_sharp
#print axioms ShortKV.zeroFreeXi_KV
#print axioms DetectEM.density_unconditional
#print axioms HalfPlanePNT.logDeriv_le_of_zeroFree
#print axioms HalfPlanePNT.psi_isBigO_of_zeroFree
#print axioms BohrKV.shell_of_KV
#print axioms HalfPlanePNT.psi_isBigO_eleven_twelfths
#print axioms PsiExponent.Theta_le
#print axioms PsiExponent.half_le_Theta
#print axioms Eis.ne_zero_of_re_gt_eleven_twelfths
#print axioms HalfPlaneJoins.zeta_band_eleven_twelfths
#print axioms BohrLandauCore.tendsto_NX_div_of_lower
#print axioms PsiExponent.zeta_ne_zero_of_Theta_lt
#print axioms PsiExponent.psi_isBigO_Theta
#print axioms PsiExponent.psi_omega_Theta
#print axioms PsiExponent.limsup_expo
#print axioms HalfPlaneLindelof.norm_le_interp
#print axioms HalfPlaneLindelof.hasDerivAt_log_norm
#print axioms HalfPlaneLindelof.logDeriv_le_interp
#print axioms HalfPlaneLindelof.zeta_bound_of_zeroFree
#print axioms HalfPlaneLindelof.zeta_bound_eleven_twelfths
#print axioms HalfPlaneLindelof.zeta_bound_Theta
#print axioms SmoothPerron.verticalIntegral_eq_smoothedSum
#print axioms SmoothPerron.verticalIntegral_shift
#print axioms SmoothPerron.mellin_le_geom
#print axioms SmoothPerron.norm_smoothedSum_sub_le
#print axioms SmoothPerron.verticalIntegral_integrand_shift
#print axioms SmoothPerron.smoothedSum_eq_verticalIntegral_left
#print axioms MertensExponent.mertens_isBigO_of_zeroFree
#print axioms MertensExponent.mertens_isBigO_eleven_twelfths
#print axioms MertensExponent.mertens_isBigO_Theta
#print axioms MertensExponent.mertens_omega_Theta
#print axioms MertensExponent.rh_iff_Theta_eq_half
#print axioms MertensExponent.rh_iff_mertens

/- Lagarias's criterion, RH iff `σ(n) ≤ H_n + e^{H_n} log H_n` for every `n ≥ 1`, from Robin's theorem taken as two
hypotheses (`formalisations/lagarias-criterion.md`); its finite part, `1 ≤ n ≤ 5040`, is a certificate the kernel
checks. -/
#print axioms LagariasCriterion.lagarias_criterion
#print axioms LagariasCriterion.lagarias_upto_5040

/- The evaporation rate of the orbit form (`formalisations/ball-rate.md`): the collapse lemma and its rate form, the
persistence of a negative vector, the explicit witness level of a dominant crossing and of a single crossing, the
approach `lim sup λ_N ≤ 0`, the form under RH as a sum over the zeros and the rate under a sampling hypothesis, and
the flat model's uniform margin. -/
#print axioms BallRate.rh_of_frequently_balanced
#print axioms BallRate.rh_of_excess_le_inv
#print axioms BallRate.neg_persists
#print axioms BallRate.witness_level
#print axioms BallRate.witness_level_single
#print axioms BallRate.approach
#print axioms BallRate.hasSum_form
#print axioms BallRate.rate_of_sampling
#print axioms BallRate.flatForm_eq_kerFlat
#print axioms BallRate.flat_margin

/- The rate of the orbit form from the gaps between the zeros (`formalisations/ball-rate.md`): the mean value theorem
on `[1, N]` both ways, the cell discretisation, sampling at the zeros and `λ_N ≥ (1 + log N)/(80T₁)` under RH and a
gap hypothesis, the polynomial, quasi-polynomial and doubly exponential rates from gaps `K/log u`, `K/√(log u)` and
`K/log log u`, and `BallRate.SamplingAtZeros` from bounded normalised gaps. -/
#print axioms BallSampling.meanValue
#print axioms BallSampling.cells_bound
#print axioms BallSampling.exists_sampling
#print axioms BallSampling.rate_of_gaps
#print axioms BallSampling.rate_of_zeroGaps
#print axioms BallSampling.rate_of_gapsLog
#print axioms BallSampling.rate_of_gapsSqrt
#print axioms BallSampling.rate_of_gapsLogLog
#print axioms BallSampling.samplingAtZeros_of_gapsLog

/- The density of the zeros samples the Dirichlet polynomials (`formalisations/ball-rate.md`): Mertens' bound
`Σ_{n ≤ M} Λ(n)/n ≤ log M + log 4 + 4`, and `≤ log M + log 4 + 1` from Stirling, the Schur bound for Landau's form
with each constant, Weil's explicit formula for the test
function `|D|²·(Gaussian window at ±T₀)`, the density bound under RH, and `λ_N ≥ 10⁻¹²/(N log³N)` under RH. -/
#print axioms BallDensity.mertens_le
#print axioms BallDensity.landau_le
#print axioms BallDensity.mertens_le_sharp
#print axioms BallDensity.landau_le_sharp
#print axioms BallDensity.weil_htest
#print axioms BallDensity.density_bound
#print axioms BallDensity.rate_rh

/- Sampling at the zeros up to height `T ≍ N` (`formalisations/ball-rate.md`): Weil's explicit formula for
`|D|²·Φ(t/T)` with the minorant `Φ(y) = y²(1 − y²)sinc⁶(by)`, the Fejér-kernel mean-value bound for `|D|²`, the
conjecture `BallRate.SamplingAtZeros (1/100) e²⁴ 0` under RH, and `λ_N ≥ 1/(200e²⁴N)` under RH. -/
#print axioms BallCutoff.weil_htC
#print axioms BallCutoff.integral_Kc_majR_le
#print axioms BallCutoff.sampling_rh
#print axioms BallCutoff.rate_cut

/- Sampling at the zeros in its natural form (`formalisations/ball-rate.md`): the Fejér-smoothed mass of `|D|²`,
`∫|D|²(E ⋆ F_a) = Σc_j²·∫E` once `2aN ≤ 1`, and under RH, `Σ_{|γ_ρ| ≤ T}|V_x(ρ)|² ≥ (T/11)(log(T/N) − 7)Σ x_n² n` for
every `T ≥ 2000N`, so `≥ (T/22)log(T/N)Σ x_n² n` for `T ≥ e¹⁴N`; the conjecture `BallRate.SamplingAtZeros (1/11) e⁸ 0`
under RH, and `λ_N ≥ 1/(22e⁸N)` under RH; keeping Landau's slack `G(c) ≥ 0`, the frame bound
`(T/11)((log(T/N) − 7)Σ x_n² n + G(c))` and `Q_N(x) ≥ (Σ x_n² n + G(c))/(22e⁸N)` under RH. -/
#print axioms BallSharp.integral_Kc_conv
#print axioms BallSharp.sampling_log
#print axioms BallSharp.sampling_log_clean
#print axioms BallSharp.sampling_e8
#print axioms BallSharp.rate_sharp
#print axioms BallSharp.sharp_bound_slack
#print axioms BallSharp.rate_slack

/- Under RH no polynomial of length `N` vanishes at every zero up to height `2000N`: real `x` in the form
`Σ x_n n^ρ`, and complex `b` in the form `Σ b_n n^{−s}`. -/
#print axioms BallSilent.eq_zero_of_silent
#print axioms BallSilent.dirichlet_eq_zero

/- The rate from above (`formalisations/ball-rate.md`): the alternating tail `Σ_{N < n ≤ M}(−1)^{n+1}n^{−s}` by Abel
summation; under RH, the mean value of `|V_x|²` on `|γ| ≤ r` from above, by Weil's explicit formula for `|D|²M_r`, and
at the alternating vector `x_n = (−1)^{n+1}/n`; `|V_x(ρ)| ≤ 20/√N` for that vector at the zeros with `|γ| ≤ 2N`, from
PNT+'s `ζ₀`; `λ_N ≤ 67(1 + log N)/N` under RH; and `λ_N ≪ log N/N` unconditionally. -/
#print axioms BallUpper.tail_le
#print axioms BallUpper.upper_mean
#print axioms BallUpper.mean_xa_le
#print axioms BallUpper.form_xa_le
#print axioms BallUpperEta.dpoly_xa_le
#print axioms BallUpperEta.rate_upper_rh
#print axioms BallUpperEta.rate_upper

/- The Landau gap from below (`formalisations/ball-rate.md`): for `N ≥ 3` and every real `c`,
`5Σc_n² + G(c) ≥ (√log N/2)Σc_n²/n`, by a ground-state argument on the edges `(j, jn)` with the profile
`√(u² + 4log N) − u`; so `Σx_n² n + G(c) ≥ (√log N/10)Σx_n²` with `c_n = x_n√n`, and `λ_N ≥ √log N/(220e⁸N)` under
RH. -/
#print axioms BallGap.gap_ge
#print axioms BallGap.edge_law
#print axioms BallGap.rate_gap

/- The pivots of the orbit form (`formalisations/ball-rate.md`): for `N ≥ 1` and every real `c`,
`Σc_n² + G(c) ≥ (log N/2 + log 4 + 2)c_N²`, since the vertex `N` of Landau's form has the parents `N/q`, `q` a prime
power dividing `N`, and `Σ_q Λ(q) = log N`; so under RH `Q_N(x) ≥ (log N/2 + log 4 + 2)/(22e⁸)·x_N²`, the pivots
tend to infinity, and the pivot inequality `d_k ≥ d_1` of the orbit-lattice conjecture holds for `log k ≥ 7100`.
With `BallWeil.rh_of_pivots`: the conjecture is RH together with the pivot inequalities for `log k < 7100`. And RH
holds if and only if `Q_N(a) ≥ (log 4 + 2)/(22e⁸)` at every nonzero integer vector `a`: the orbit spans a lattice
exactly under RH. -/
#print axioms BallPivot.slack_top
#print axioms BallPivot.pivot_ge
#print axioms BallPivot.orbitLattice_of_log_ge
#print axioms BallPivot.pivot_tendsto
#print axioms BallPivot.orbitLattice_iff
#print axioms BallPivot.top_index_le
#print axioms BallPivot.lattice_ge
#print axioms BallPivot.rh_iff_lattice

/- The pivot inequality for every `k` (`formalisations/ball-rate.md`): RH holds if and only if the orbit-lattice
conjecture does. The explicit formula with the weight `φ(t/N)/N²`, `φ(s) = (999/1000)(1 − K(s/5))/s²`, whose transform
has support `4/5`, so that the prime side is Landau's form exactly; the archimedean minorant `μ = φλ − r` of transform
support `1` and mass `≥ (7/8)φ̂(0)`, below `φ(s)(L(Ns) − log N)` for every `N ≥ 2` by an exact interval certificate;
and the top-vertex bound with Mertens' constant `81/100`. Under RH `d_N ≥ 0.0577 > d_1` for every `N ≥ 2`; so RH holds
if and only if `w_1` is a shortest vector of the orbit lattice, and under RH `±w_1` are the only shortest vectors. -/
#print axioms PivotTop.mertens_le_uniform
#print axioms PivotTop.top_bound
#print axioms PivotPhi.integral_phi_cos
#print axioms PivotPhi.phi_mul_le
#print axioms PivotPhi.phiE_strip
#print axioms PivotPhi.norm_phiE_I_le
#print axioms PivotMinorFT.integral_mu_cos_eq_zero
#print axioms PivotMinorFT.integral_mu_ge
#print axioms PivotCert.mu_le
#print axioms PivotSharp.form_ge
#print axioms PivotSharp.pivot_ge_rh
#print axioms PivotSharp.orbitLattice_of_rh
#print axioms PivotSharp.rh_iff_orbitLattice
#print axioms PivotSharp.lattice_gap
#print axioms PivotSharp.shortest_of_rh
#print axioms PivotSharp.shortest_unique
#print axioms PivotSharp.rh_iff_shortest
#print axioms BallSlope.form_pos
#print axioms BallSlope.OrbitSpace.covol_ge
#print axioms BallSlope.OrbitSpace.covol_sq_ge
#print axioms BallSlope.OrbitSpace.maxSlope
#print axioms BallSlope.OrbitSpace.covol_top
#print axioms BallSlope.OrbitSpace.deg_top
#print axioms BallSlope.OrbitSpace.det_ge
#print axioms BallSlope.OrbitSpace.inner_mulMap
#print axioms BallSlope.OrbitSpace.norm_mulMap
#print axioms BallSlope.OrbitSpace.norm_mulMapL_le
#print axioms BallSlope.OrbitSpace.rk_img_mul
#print axioms BallSlope.OrbitSpace.deg_img_mul
#print axioms BallSlope.OrbitSpace.bost_mul
#print axioms BallSlope.OrbitSpace.mul_frame

/- The orbit form is Weil's form on a window (`formalisations/ball-rate.md`): on `Σ_n x_n = 0`, `Q_N(x)` is Weil's form
of the step function `u^{1/2}Σ_n x_n 1_{(0, n]}(u)` on `[1, N]`, by the explicit formula for `ĝ(z)ĝ(−z)` at any parity. Under
RH the form is `≥ 0.0577` at every nonzero integer-valued step function, and `≥ (√log N/(220e⁸N³))‖g‖²` on all of them. -/
#print axioms OrbitWindow.weilQg_hasSum
#print axioms OrbitWindow.form_eq_weilQg
#print axioms OrbitWindow.weilQg_step_int_ge
#print axioms OrbitWindow.weilQg_step_ge

/- The inverse theorem on the arithmetic class, first half (`formalisations/ball-rate.md`): for the vectors
`n·x_n = Σ_{d ∣ n, d ≤ D₀} E_d(n/N)` with bounded Lipschitz profiles that vanish beyond `1`, and `G = Σ_d E_d/d`,
`V_x(ρ) = N^ρ·Ĝ(ρ) + O(1)` at a zero, by a Riemann sum with an integrable singularity. So under RH a zero with
`Ĝ(ρ) ≠ 0` makes `Q_N(x) ≥ c·N`, and a vector of the class with `Q_N(x) = O((log N/N)·Σx_n²)` has `Ĝ(ρ) = 0` at
every zero. -/
#print axioms BallLoud.sum_profile_sub_le
#print axioms BallLoud.norm_dpoly_classVec_ge
#print axioms BallLoud.loud
#print axioms BallLoud.loud_sum
#print axioms BallLoud.carries_zeta
#print axioms BallLoud.quiet_carries_zeta

/- The low zeros (`formalisations/ball-rate.md`): under RH, the zeros above `8N` contribute at most
`(4Σc_n² + G(c)/2)/N` and a pole term to `Q_N(x)`, by `BallUpper.upper_mean` on dyadic shells; and a vector supported
on `[1, M]` has `Q_N(x) ≥ Σx_n²/(22e⁸M)`. -/
#print axioms BallLow.short_le
#print axioms BallLow.high_le

#print axioms MertensExponent.limsup_mexpo
#print axioms MertensExponent.moebius_tendsto_of_Theta_lt
#print axioms MertensExponent.moebius_not_tendsto_of_lt_Theta
#print axioms MertensExponent.moebiusAbscissa_eq_Theta
#print axioms HalfPlaneJoinsPNT.weil_twins_rate_Theta
#print axioms HalfPlaneJoinsPNT.psiOmegaSqrt_of_not_RH
#print axioms DivisorExponent.integral_pow_mul_cexp
#print axioms DivisorExponent.inv_sub_one_pow_eq_integral
#print axioms DivisorExponent.LSeries_dk
#print axioms DivisorExponent.zeta_pow_eq
#print axioms DivisorExponent.verticalIntegral_inv_sub_one_pow
#print axioms DivisorExponent.smoothedSum_dk_eq
#print axioms DivisorExponent.norm_remainder_le
#print axioms DivisorExponent.coeff_Pk
#print axioms DivisorExponent.natDegree_Pk_eq
#print axioms DivisorExponent.divisor_isBigO_of_zeroFree
#print axioms DivisorExponent.divisor_isBigO_eleven_twelfths
#print axioms DivisorExponent.divisor_isBigO_Theta
#print axioms ChiPNT.sum_isBigO_of_zeroFree
#print axioms ChiPNT.psiChi_isBigO_of_zeroFree
#print axioms ChiPNT.psiChi_isBigO_eleven_twelfths
#print axioms PNTProgressions.sum_dvd_le_log
#print axioms PNTProgressions.sum_not_coprime_le
#print axioms PNTProgressions.psiChi_one
#print axioms PNTProgressions.psiAP_eq_sum
#print axioms PNTProgressions.psiAP_isBigO
#print axioms ChiPNT.sum_le_uniform
#print axioms ChiUniform.psiChi_le_uniform
#print axioms Littlewood.norm_LSeries_le_of_sum_le
#print axioms Littlewood.logDeriv_le_loglog
#print axioms Littlewood.norm_LFunction_le_real
#print axioms Littlewood.abs_log_norm_LFunction_one_le
#print axioms Littlewood.norm_LFunction_one_le
#print axioms Littlewood.norm_LFunction_one_ge
#print axioms Littlewood.norm_logDeriv_one_le
#print axioms LeastNonresidue.re_psiChi_ge
#print axioms LeastNonresidue.rpow_le_of_forall_eq
#print axioms LeastNonresidue.exists_prime_eq
#print axioms LeastNonresidue.exists_prime_ne_one
#print axioms LeastNonresidue.exists_nonsquare_le
#print axioms LeastNonresidue.exists_nonsquare_le_rpow
#print axioms SquarefreeCount.sum_sqf_eq
#print axioms SquarefreeCount.hasSum_moebius_div_sq
#print axioms GSKron.gs_kron_pos
#print axioms GSKron.gs_kron_neg
#print axioms GSUncond.moment_pos_unconditional
#print axioms GSUncond.moment_neg_unconditional
#print axioms GSNu.nu1_eq
#print axioms GSNu.delta_pos_closed
#print axioms GSNu.delta_neg_closed
#print axioms GSPrim.primitive_pos
#print axioms GSPrim.primitive_neg
#print axioms GSTail.tail_pos
#print axioms GSTail.tail_neg
#print axioms GSHcount.hcount_pos
#print axioms GSHcount.hcount_neg
#print axioms MomentConv.tendsto_of_moments
#print axioms MomentConv.ext_of_moments
#print axioms RandModel.ae_tendsto_X
#print axioms RandModel.integrable_exp_X
#print axioms RandModel.integrable_exp_abs_ν
#print axioms RandModel.integrable_pow_ν
#print axioms ModelMoments.moment_pos_model
#print axioms ModelMoments.moment_neg_model
#print axioms ModelTrunc.moment_A_tendsto
#print axioms QuantMoments.moment_quant_pos
#print axioms QuantMoments.moment_quant_neg
#print axioms D2Dist.moments_pos
#print axioms D2Dist.moments_neg
#print axioms D2Dist.dist_pos
#print axioms D2Dist.dist_neg
#print axioms NoAtoms.ν_singleton
#print axioms D2Density.K1_pos
#print axioms D2Density.d2_density_log
#print axioms D2Hdist.hdist_pos
#print axioms D2Hdist.hdist_neg
#print axioms D2Hdist.d2_density_pos
#print axioms D2Hdist.d2_density_neg
#print axioms PsiOmega.hasSum_K1
#print axioms PsiOmega.K1C_pos
#print axioms D2Parity.kron_pos
#print axioms D2Parity.kron_neg
#print axioms D2Good.d2_density_pos'
#print axioms D2Good.d2_density_neg'
#print axioms PsiOmega.theoremB
#print axioms PsiOmega.rootNumber_eq_neg_one_pow
#print axioms PsiOmega.weil_XiZ
#print axioms PsiOmega.K1Z_eq
#print axioms PsiOmega.K1Z_pos
#print axioms PsiOmega.theoremBZ
#print axioms D2Good.d2_density_pos_B
#print axioms D2Good.d2_density_neg_B
#print axioms CAClosed.cA_zero
#print axioms CAClosed.cA_one
#print axioms D2Good.d2_density_pos_closed
#print axioms D2Good.d2_density_neg_closed
#print axioms SquarefreeCount.abs_sub_sum_le
#print axioms SquarefreeCount.abs_sum_sqf_sub_le
#print axioms SquarefreeCount.squarefree_isBigO_of_zeroFree
#print axioms SquarefreeCount.squarefree_isBigO_twelve_25ths
#print axioms SquarefreeCount.squarefree_isBigO_Theta
#print axioms SmoothPerron.mellin_le_geom_of
#print axioms ExplicitSmooth.contDiff_ν₀
#print axioms ExplicitSmooth.mass_ν₀
#print axioms ExplicitSmooth.mellin_ν₀_le_geom
#print axioms LogDerivDisc.logDeriv_le_uniform_of
#print axioms ChiPNT.sum_le_uniform_of
#print axioms ChiUniform.psiChi_le_uniform_of
#print axioms Littlewood.logDeriv_le_loglog_of
#print axioms Littlewood.abs_log_norm_LFunction_one_le_of
#print axioms LeastNonresidue.exists_nonsquare_le_of
#print axioms LeastNonresidue.exists_nonsquare_le_rpow_of
#print axioms ExplicitConstants.psiChi_le_explicit
#print axioms ExplicitConstants.logDeriv_le_explicit
#print axioms ExplicitConstants.norm_LFunction_one_le_explicit
#print axioms ExplicitConstants.norm_LFunction_one_ge_explicit
#print axioms ExplicitConstants.norm_logDeriv_one_le_explicit
#print axioms ExplicitConstants.exists_prime_eq_explicit
#print axioms ExplicitConstants.exists_prime_eq_13
#print axioms ExplicitConstants.exists_nonsquare_le_explicit
#print axioms ExplicitConstants.exists_nonsquare_le_13
#print axioms ExplicitConstants.exists_nonsquare_le_rpow_explicit
#print axioms QuadRing.int_of_mul_sq
#print axioms QuadRing.exists_eq
#print axioms QuadRing.minpoly_eq
#print axioms QuadRing.isIntegral_iff
#print axioms QuadRing.discr_eq_of_basis
#print axioms QuadRing.span_θ₁
#print axioms QuadRing.adjoin_θ₁
#print axioms QuadRing.discr_θ₁
#print axioms QuadRing.minpoly_θ₁
#print axioms QuadRing.span_θ₂
#print axioms QuadRing.adjoin_θ₂
#print axioms QuadRing.discr_θ₂
#print axioms QuadRing.minpoly_θ₂
#print axioms QuadRing.exists_sqrt
#print axioms QuadSplit.split_of_factors
#print axioms QuadSplit.ramified_of_factors
#print axioms QuadSplit.inert_of_factors
#print axioms QuadSplit.split_of_root
#print axioms QuadSplit.ramified_of_root
#print axioms QuadSplit.inert_of_no_root
#print axioms QuadSplit.ramified_of_dvd₂
#print axioms QuadSplit.ramified_two₂
#print axioms QuadSplit.split₂
#print axioms QuadSplit.inert₂
#print axioms QuadSplit.ramified_of_dvd₁
#print axioms QuadSplit.split₁
#print axioms QuadSplit.inert₁
#print axioms QuadSplit.split_two₁
#print axioms QuadSplit.inert_two₁
#print axioms QuadKronecker.jacBot_natCast
#print axioms QuadKronecker.jacTop_natCast
#print axioms QuadKronecker.jacobiSym_natAbs
#print axioms QuadKronecker.jacobiSym_two_natAbs
#print axioms QuadKronecker.type_one
#print axioms QuadKronecker.type_two_three
#print axioms QuadKronecker.dedekindZeta_eq
#print axioms QuadKronecker.ne_one_of_eq
#print axioms QuadKronecker.exists_kronecker
#print axioms QuadKronecker.classNumber_formula
#print axioms QuadClassNumber.classNumber_ge
#print axioms QuadClassNumber.classNumber_le
#print axioms QuadClassNumber.classNumber_ge_sqrt
#print axioms QuadClassNumber.regulator_mul_classNumber_ge
#print axioms QuadClassNumber.regulator_mul_classNumber_le
#print axioms QuadClassNumber.regulator_mul_classNumber_ge_sqrt
#print axioms QuadClassNumber.classNumber_ge_loglog
#print axioms QuadClassNumber.regulator_mul_classNumber_ge_loglog
#print axioms QuadClassNumber.exists_inert_le
#print axioms QuadClassNumber.exists_split_le
#print axioms QuadClassNumber.exists_inert_le_13
#print axioms QuadClassNumber.exists_split_le_13
#print axioms QuadClassNumber.eulerKronecker
#print axioms PNTMertens.sum_mangoldt_div_log_eq
#print axioms PNTMertens.E₂Λ.abs_le
#print axioms LittlewoodSharp.norm_LFunction_one_bounds_of
#print axioms LittlewoodSharp.norm_LFunction_one_bounds_sharp
#print axioms ClassNumberSharp.classNumber_ge_sharp
#print axioms ClassNumberSharp.classNumber_le_sharp
#print axioms ClassNumberSharp.regulator_mul_classNumber_ge_sharp
#print axioms ClassNumberSharp.regulator_mul_classNumber_le_sharp
#print axioms ClassNumberSharp.classNumber_ge_85
#print axioms ClassNumberSharp.regulator_mul_classNumber_ge_55
#print axioms ClassNumberSharp.abs_discr_lt_of_classNumber_eq_one

/- Gauss's class number one problem (`formalisations/class-number-one.md`): an imaginary quadratic field has class
number one if and only if its discriminant is `−3, −4, −7, −8, −11, −19, −43, −67` or `−163`. Only if: the bound
`|D_K| < 2.5·10⁷` above, the norm form of `𝓞 K` (a principal ideal of prime norm `p` forces `|D_K| ≤ 4p`), and the
search `heegner_or_good`, which the kernel checks in the 32 computations of `ClassNumberOneCertP0`, …, `P3`. If:
Minkowski's bound, with every prime up to it inert. -/
#print axioms QuadPrincipal.abs_discr_le_of_norm
#print axioms QuadPrincipal.classNumber_eq_one_of_inert
#print axioms ClassNumberOne.heegner_or_good
#print axioms ClassNumberOne.discr_of_classNumber_eq_one
#print axioms ClassNumberOne.classNumber_eq_one_of_discr
#print axioms ClassNumberOne.classNumber_eq_one_iff
#print axioms Subconvexity.zeta_strip_of_zeroFree
#print axioms Subconvexity.zeta_strip_eleven_twelfths
#print axioms Subconvexity.zetaCritBound_of_zeroFree
#print axioms Subconvexity.zetaCritBound_five_24
#print axioms Subconvexity.convexityBound
#print axioms Subconvexity.zetaCritBound_Theta
#print axioms Subconvexity.lindelof_of_RH
#print axioms Subconvexity.zeta_strip_of_crit
#print axioms Subconvexity.zeta_strip_eleven_twelfths_of_crit
#print axioms Subconvexity.zeta_strip_eleven_twelfths_of_weyl
#print axioms InghamDensity.detect_identity
#print axioms InghamDensity.trichotomy
#print axioms InghamDensity.densityXi_of_zetaCrit
#print axioms InghamDensity.inghamFromC
#print axioms InghamDensity.densityXi_17_6
#print axioms InghamDensity.densityXi_Theta
#print axioms InghamDensity.densityHypothesis_of_lindelof
#print axioms InghamDensity.short_primes_Theta
#print axioms ZetaFourth.afe_xi
#print axioms ZetaFourth.zeta_fourth_moment
#print axioms ZetaIngham.nx_ingham
#print axioms ZetaKernel.hm_duality_pts
#print axioms ZetaKernel.norm_kz_le
#print axioms ZetaKernel.power_count_pts
#print axioms ZetaHuxley.nx_huxley
#print axioms ZetaHuxley.densityXi_twelve_fifths
#print axioms ZetaHuxley.short_primes_seven_twelfths
#print axioms AlmostAll.arch_far
#print axioms AlmostAll.head_mean_square
#print axioms AlmostAll.almost_all_of_density
#print axioms AlmostAll.almost_all_short_primes
#print axioms ZetaGMLV.gm_prop31_one
#print axioms ZetaGMLV.gm_large_values
#print axioms ZetaGMWin.nx_gm
#print axioms ZetaGMIngham.nx_ingham13
#print axioms ZetaGMHux.nx_gmh
#print axioms ZetaGMDensity.densityXi_thirty_thirteenths
#print axioms ZetaGMDensity.short_primes_seventeen_thirtieths
#print axioms ZetaGMDensity.almost_all_short_primes_two_fifteenths
#print axioms LogDerivDisc.disc_point_ball
#print axioms LogDerivDisc.logDeriv_le_ball
#print axioms InghamDensity.norm_Gamma_exp_le
#print axioms ChiUniform.LFunction_ctr_inv_le
#print axioms ChiUniform.logDeriv_LFunction_right
#print axioms Linnik.perron_exp
#print axioms Linnik.logDeriv_LFunction_le
#print axioms Linnik.norm_Sx_le
#print axioms Linnik.totient_mul_SAP
#print axioms Linnik.re_Sx_one_ge
#print axioms Linnik.SAP_le_of_noPrime
#print axioms Linnik.error_le
#print axioms Linnik.total_le
#print axioms Linnik.prime_in_class
#print axioms Linnik.linnik_of_charDensity
#print axioms Linnik.charDensity_twelve
#print axioms Linnik.linnik_twelve
#print axioms LinnikHybrid.mean_value_row
#print axioms LinnikHybrid.sum_chars_norm_sq_le
#print axioms LinnikHybrid.mean_value_chars
#print axioms LinnikHybrid.large_values_chars
#print axioms LinnikHybrid.large_values_chars_off
#print axioms LinnikPoints.large_values_points
#print axioms SieveSmooth.indicator_sub_G
#print axioms SieveSmooth.pow_mul_norm_fourier_GC_le
#print axioms SieveSmooth.integrable_fourier_GC
#print axioms LinnikStep.class1_step
#print axioms LinnikStep.count_step
#print axioms LinnikStep.charDensity_step
#print axioms SieveLemma1.perron_weight
#print axioms SieveLemma1.norm_Sw_le
#print axioms SieveWeight.exists_mellin_bound
#print axioms SieveWeight.norm_Sw_wy_le
#print axioms SieveWeight.norm_Sp_le
#print axioms SieveTypeII.sum_chars_dp_sq_le
#print axioms SieveRough.psi_le
#print axioms SieveOmegaB.log_le_half_sub_inv
#print axioms SieveOmegaB.omB_le_w1
#print axioms SieveOmegaB.omB_mono
#print axioms SieveOmegaB.omB_anti
#print axioms SieveOmegaB.lnT_ge
#print axioms SieveOmegaB.omF_ge
#print axioms SieveCert.omegaC_le_w
#print axioms SieveRough.super_M
#print axioms SieveSep.sum_sep
#print axioms SieveSep.sep_bound
#print axioms SieveTypeIB.sum_bilinear
#print axioms SieveSpline.what_spl
#print axioms SieveSpline.norm_what_spl_tail
#print axioms SieveSpline.norm_Ew_spl_le
#print axioms SieveTypeIB.card_fiber_cong_le
#print axioms SieveTypeIB.typeIB_bound_wide
#print axioms SieveSpline.typeIB_spline_wide
#print axioms SieveTypeIBPairWide.typeIB_sharp0_wide
#print axioms SieveTypeIBPairWide.pair_le_wide
#print axioms SieveTypeIBSumWide.bdPW_le
#print axioms SieveTypeIBSumWide.leaves_family_wide
#print axioms SieveTypeIBAsymWide.bdUW_le_pow
#print axioms SieveTypeIBAsymWide.leaves_ib_wide
#print axioms SieveBrun.bonferroni
#print axioms SieveBrun.fundamental
#print axioms SieveBrun.gap_le
#print axioms SieveCount.card_A
#print axioms SieveCount.card_B
#print axioms SieveRanges.rng_sum_le
#print axioms SieveRanges.sum_log_div_le
#print axioms SieveRanges.rng_sum_le_three
#print axioms SieveGap.family_leaves_le
#print axioms SieveGap.gap_at
#print axioms SieveFillTree.tree_last
#print axioms SieveFill.prop6_fill_core
#print axioms SieveFillComp.prop6_fill
#print axioms SieveFillComp.prop6_fill_at
#print axioms SieveAd.fillTests_sound
#print axioms SieveAd.okJ2
#print axioms SieveAd.okJ3
#print axioms SieveAd.evJ_fill_core
#print axioms SieveAd.evJ_two_core
#print axioms SieveAd.evI_twoE
#print axioms SieveAd.frozTests_sound
#print axioms SieveAd.bd_flip_core
#print axioms SieveAd.bd_flipCostD
#print axioms SieveAd.altFD_sound
#print axioms SieveAd.solveD_sound
#print axioms SieveAd.pr_of_partD
#print axioms SieveAd.fillTestsF_eq
#print axioms SieveAd.frozTestsC_okI
#print axioms SieveAd.frozTestsC_okJ
#print axioms SieveAd.rules_frozC
#print axioms SieveLeaf.leaf_A
#print axioms SieveLeaf.leaf_B
#print axioms SieveLeaf.leaf_gap
#print axioms SieveLeaf.prod_T_le
#print axioms SieveLeaf.prod_primesBelow_le
#print axioms SieveDyadic.sum_bump
#print axioms SieveRoughTuple.sum_rough_eq
#print axioms SieveDecomp.famI_vanish
#print axioms LinnikHuxStep.class1_gen
#print axioms LinnikHuxStep.count_gen
#print axioms LinnikHuxStep.charDensity_gen
#print axioms LinnikHuxStep.charDensity_step'
#print axioms SieveTypeIIGen.card_bin_gen
#print axioms SieveTypeIIGen.prod_MB_le_gen
#print axioms LinnikInghamC.charDensity_ingham_c
#print axioms LinnikWeyl.class2_empty
#print axioms LinnikHuxStepY.charDensity_genY
#print axioms LinnikStairs7.charDensity_in7_0
#print axioms LinnikStairs7.charDensity_hy_0
#print axioms LinnikStairs7.charDensity_hy_top
#print axioms SieveTypeIIHM.dp_eq_pv
#print axioms SieveTypeIIHM.sum_bin_hm
#print axioms SieveTypeIIHM.offK_bound
#print axioms SieveTypeIIHM.hm_duality_wt
#print axioms SieveTypeIIHM.sum_bin_hm_sq
#print axioms SieveTypeIIHM.sum_bin_two
#print axioms SieveTypeIIHM.sum_typeII_two_bins
#print axioms SieveTypeIIHM.bin_bound_two
#print axioms SieveTypeIIHM.twoBound_of_long
#print axioms SieveTypeIIHM.typeII_two_gen
#print axioms SieveTypeIIHM.typeII_two_gen4
#print axioms SieveTypeIIHM.sum_chars_dp_pow_le
#print axioms SieveTypeIIHM.card_large_le
#print axioms SieveTypeIIHM.sum_typeII_cls
#print axioms SieveTypeIIHM.bin_bound_exp
#print axioms SieveTypeIIHM.card_Sp_large
#print axioms SieveTypeIIHM.card_Sp_pow_large
#print axioms SieveTypeIIHM.card_Sp_large_lv
#print axioms SieveTypeIIHM.typeII_res
#print axioms SieveUnwGen.unw_gen_lo
#print axioms SieveTypeIIHM.box_res
#print axioms SieveTypeIIHM.typeII_gcmp_res
#print axioms SieveTypeIIHM.chainTU_res
#print axioms SieveTypeIIHM.box_res_gen
#print axioms SieveTypeIIHM.chain_res_core
#print axioms SieveTypeIIHM.full_res_exp
#print axioms SieveResTest.resT_sound
#print axioms SieveResTest.resT_sound_cells
#print axioms SieveResTest.lvU_le
#print axioms SieveResTest.resX_sound_cells
#print axioms SieveAd.resTestsFY_sound
#print axioms SieveAd.pr_of_partDY_at
#print axioms SieveAd.pr_of_partDYS_at
#print axioms SieveAd.cfgIMY
#print axioms SieveTypeIIHM.chain_res_exp
#print axioms SieveAd.evI_resE
#print axioms SieveAd.resTestsF_sound
#print axioms SieveAd.evIF_froz_resT
#print axioms SieveAd.rules_frozResC
#print axioms SieveAd.pr_of_partDR_at
#print axioms SieveTypeIIHM.chain_res_cof
#print axioms SieveAd.evI_resCE
#print axioms SieveAd.resTestsFC_sound
#print axioms SieveAd.evIF_froz_resC
#print axioms SieveAd.evIF_froz_resTC
#print axioms SieveResTest.resXH_sound_cells
#print axioms SieveAd.resTestsFCH_sound
#print axioms SieveAd.pr_of_partDRCH_at
#print axioms SieveAd.resTestsFYH_sound
#print axioms SieveAd.pr_of_partDYCH_at
#print axioms SieveTypeIIHM.zone_leaf
#print axioms SieveLeafTwo.typeIITwoAt_leaf
#print axioms SieveLeafTwo.leaf2_bound
#print axioms SieveLeafTwo.leavesE_of_zone
#print axioms SieveLeafTwo.typeIITwoAt_leafX
#print axioms SieveLeafSplit.tree_leaves_le3
#print axioms SieveTwoCompE.prop6_two3_at
#print axioms SieveFillCompE.prop6_fill3_at
#print axioms SieveLeafZoneX.leafZoneX_of_XL
#print axioms SieveLeafZoneX.leafXR_sound
#print axioms SieveTypeIIHM.typeII_two_long
#print axioms SieveTypeIIHM.zonePiece_OO
#print axioms SieveTypeIIHM.zonePiece_HH
#print axioms SieveCurveHx.charDensity_hxT
#print axioms SieveCurveHx.counts_hx
#print axioms SieveTwoZone7D.zone_hx
#print axioms SieveTwoZone7D.typeII_two_hx
#print axioms SieveFamilyGen.family_bound_gen
#print axioms SieveFamilyGen.sharp_explicit_gen
#print axioms SieveFamilyGen.sharp_gen
#print axioms SieveFamilyTwo.typeIITwoAt_hx
#print axioms SieveFamilyTwo.typeIITwoAt_long
#print axioms SieveFamilyTwo.box_two
#print axioms SieveFamilyTwo.typeII_sharp_two
#print axioms SieveUnwGen.unw_gen
#print axioms SieveUnwTwo.typeII_unw_two
#print axioms SieveTwoCross.BilBd.cmp_list
#print axioms SieveTwoCross.kern_eq
#print axioms SieveTwoTuples.sum_padded_mul
#print axioms SieveTwoTuples.sum_padded_fin
#print axioms SieveTwoTuples.card_fiber_le
#print axioms SieveTwoTuples.box_cross
#print axioms SieveTwoChain.chain_two
#print axioms SieveTwoP6.prop6_two_core
#print axioms SieveTwoTerm.sum_full_eq
#print axioms SieveTwoTerm.chain2_bound
#print axioms SieveTwoTerm.chain2R_bound
#print axioms SieveTwoTerm.chain2R_at
#print axioms SieveTwoTerm.chainOK2_of_zone
#print axioms SieveP6LeavesWide.leaves_chain_wide
#print axioms SieveP6LeavesWide.leavesOK_wide
#print axioms SieveTwoComp.prop6_two
#print axioms SieveTwoComp.prop6_two_at
#print axioms SieveAd.linnik_tree
#print axioms SieveAd.linnik_tree_at
#print axioms SieveAd.findSub2_eq
#print axioms SieveAd.bestSub_eq
#print axioms SieveAd.findSub1_eq
#print axioms SieveAd.tstarF_eq
#print axioms SieveAd.linnik_bd
#print axioms SieveAd.solveG_sound
#print axioms SieveAd.rootJ_sound
#print axioms SieveAd.famCost_sound
#print axioms SieveAd.rev_cover
#print axioms SieveAd.rev_inject
#print axioms SieveAd.bd_rev
#print axioms SieveAd.famIR_eq
#print axioms SieveAd.famJR_eq
#print axioms SieveAd.frozSolve_sound_at
#print axioms SieveAd.dJF_level_at
#print axioms SieveAd.inSlab_frozS_at
#print axioms SieveAd.inSlab_frozS_inner_at
#print axioms SieveAd.shareLe_of_box_at
#print axioms SieveAd.froz_weight_le_at
#print axioms SieveAd.bd_flip_neg_at
#print axioms SieveAd.bd_flip_pos_at
#print axioms SieveAd.bd_flip_coreB
#print axioms SieveAd.sum_famU_eq_at
#print axioms SieveAd.evJ_fill_core_at
#print axioms SieveAd.evJ_two_core_at
#print axioms SieveAd.evJ_famSet_at
#print axioms SieveAd.evJ_fam_fill_at
#print axioms SieveAd.evJ_fam_two_at
#print axioms SieveAd.evIF_frozS_at
#print axioms SieveAd.evJF_frozS_at
#print axioms SieveAd.evJF_frozP_at
#print axioms SieveAd.evJF_froz_fill_at
#print axioms SieveAd.evJF_froz_two_at
#print axioms SieveAd.full2_core_at
#print axioms SieveAd.evIF_froz_two_at
#print axioms SieveAd.frozTests_sound_at
#print axioms SieveAd.pr_of_kidsF_at
#print axioms SieveAd.pr_of_partD_at
#print axioms SieveAd.linnik_pr
#print axioms LinnikCGLLV.lv_range
#print axioms LinnikCGLLV.cgl_all
#print axioms LinnikCGLLV.taylor_pick
#print axioms LinnikCGLLV.cgl_shift
#print axioms LinnikCGLStep.block_bin_cgl
#print axioms LinnikCGLStep.class1_cgl
#print axioms LinnikCGLStep.count_cgl
#print axioms LinnikCGLMat.refined_moment_points
#print axioms LinnikCGLMat.prop46
#print axioms LinnikCGLMat.mvt_case
#print axioms LinnikCGLMat.alg112
#print axioms LinnikCGLMat.prop31_of_third
#print axioms LinnikCGLS23.third_of_s23
#print axioms LinnikCGLMellin.exists_H_bound
#print axioms LinnikCGLMellin.differentiable_H
#print axioms LinnikCGLMellin.perron_Wt
#print axioms LinnikCGLMellin.perron_gram
#print axioms LinnikCGLReflect.norm_Phi_le_far
#print axioms LinnikCGLReflect.LFunction_reflected
#print axioms LinnikCGLReflect.shift_of_bound
#print axioms LinnikCGLReflect.reflect_gram
#print axioms LinnikCGLReflect.gram_reflect
#print axioms LinnikCGLPair.norm_Eu_mul_le
#print axioms LinnikCGLPair.norm_dualT_le
#print axioms LinnikCGLPair.norm_integral_Mn_le
#print axioms LinnikCGLPair.norm_integral_Tl_le
#print axioms LinnikCGLPair.norm_gram_le
#print axioms LinnikCGLFrob.ls_points
#print axioms LinnikCGLFrob.prod_trick_points
#print axioms LinnikCGLFrob.sum_Dp_sq_le
#print axioms LinnikCGLFrob.gram_sq_le
#print axioms LinnikCGLFrob.frobOff_le
#print axioms LinnikCGLS2.LSX_le
#print axioms LinnikCGLS2.Bmax_le
#print axioms LinnikCGLS2.s2_main
#print axioms LinnikCGLS2.cgls2
#print axioms LinnikCGLFourier.hasDerivAt_F
#print axioms LinnikCGLFourier.fourier_F
#print axioms LinnikCGLFourier.lemma43
#print axioms LinnikCGLPoisson.poisson_scaled
#print axioms LinnikCGLPoisson.sum_colsP_residue
#print axioms LinnikCGLPoisson.gram_poisson
#print axioms LinnikCGLTrace.S3_eq_cube
#print axioms LinnikCGLTrace.Em_eq
#print axioms LinnikCGLTrace.S3_eq_Fm
#print axioms LinnikCGLDiag.muP_sub_mu0_le
#print axioms LinnikCGLDiag.muP_sub_mu0_le_rpow
#print axioms LinnikCGLDiag.S3_eq_all
#print axioms LinnikCGLTrunc.sum_FmT_cube
#print axioms LinnikCGLTrunc.norm_Fm_sub_FmT_le
#print axioms LinnikCGLTrunc.S3_trunc
#print axioms LinnikCGLProd.prod_eq_iter
#print axioms LinnikCGLProd.iter_swap
#print axioms LinnikCGLProd.hhat_prod
#print axioms LinnikCGLRFact.S2_triple
#print axioms LinnikCGLRFact.sum_Qk
#print axioms LinnikCGLRFact.Ip_eq
#print axioms LinnikCGLRam.norm_Cq_le
#print axioms LinnikCGLRam.Jk_decay
#print axioms LinnikCGLRam.Jk_eq_zero_of
#print axioms LinnikCGLP71.norm_Psi_le
#print axioms LinnikCGLP71.prop71
#print axioms LinnikCGLSym.prop71r
#print axioms LinnikCGLSym.Ip_cyc
#print axioms LinnikCGLSym.sum_le_three_mul
#print axioms LinnikCGLRt.local_le_Rt_sq
#print axioms LinnikCGLRt.inner_le
#print axioms LinnikCGLRt.Vr_inner_le
#print axioms LinnikCGLP72.Ip_le_It
#print axioms LinnikCGLP72.sum_Ak_regroup
#print axioms LinnikCGLP72.prop72
#print axioms LinnikCGLMom.lemma91
#print axioms LinnikCGLMom.lemma91_Rt
#print axioms LinnikCGLMom4.lemma92
#print axioms LinnikCGLMom4.lemma92_Rt
#print axioms LinnikCGLCS.sum_It_sq_le
#print axioms LinnikCGLCS.S32_le
#print axioms LinnikCGLJ.S34_le_Jint
#print axioms LinnikCGLJ.S33_le_S34
#print axioms LinnikCGLFb.contDiff_fb
#print axioms LinnikCGLFb.fb_one_ge
#print axioms LinnikCGLFb.S34_le_fb
#print axioms LinnikCGLPhi.integral_abs_iteratedDeriv_phi_le
#print axioms LinnikCGLPhi.fourier_phi_le
#print axioms LinnikCGLDecay.fb_decay
#print axioms LinnikCGLDecay.fb_decay_all
#print axioms LinnikCGLBlock.S34_le_P81
#print axioms LinnikCGLBlock.block_le
#print axioms LinnikCGL112.S3_le_blocks
#print axioms LinnikCGL112.S3_le_112
#print axioms LinnikCGLLoc.norm_esum_le_integral
#print axioms LinnikCGLLoc.norm_sq_esum_le
#print axioms LinnikCGLLoc.norm_cube_esum_le
#print axioms LinnikCGLL105.sum_triple_le
#print axioms LinnikCGLL105.lemma105
#print axioms LinnikCGLT101.sum_sq_R2_eq
#print axioms LinnikCGLT101.lemma106
#print axioms LinnikCGLL107.group_le
#print axioms LinnikCGLL107.lemma107
#print axioms LinnikCGLSep.log_sep
#print axioms LinnikCGLSep.sum_cube_le
#print axioms LinnikCGLL109.sum_cube_moment_le
#print axioms LinnikCGLL109.lemma109
#print axioms LinnikCGLL1010.lemma106'
#print axioms LinnikCGLL1010.lemma1010
#print axioms LinnikCGLCase.case_le
#print axioms LinnikCGLCase.remark103
#print axioms LinnikCGLCase.lemma1010_case
#print axioms LinnikCGLEps.lemma109_eps
#print axioms LinnikCGLEps.lemma1010_eps
#print axioms LinnikCGLEps.prop102
#print axioms LinnikCGLS3.cgls3
#print axioms LinnikCGLS3.prop31_pt
#print axioms LinnikCGLG.Jint_le_ga
#print axioms LinnikCGLG.integral_sq_ga
#print axioms LinnikCGLG.fourier_ga
#print axioms LinnikCGLPois8.poisson_S
#print axioms LinnikCGLPois8.fourier_ga_poisson
#print axioms LinnikCGLCount.count_le
#print axioms LinnikCGLAsum.sum_a_finite_le
#print axioms LinnikCGLNsum.fourier_ga_split
#print axioms LinnikCGLNsum.sum_a_fourier_ga_le
#print axioms LinnikCGLN0.sum_integral_g0_le
#print axioms LinnikCGLCov.integral_r_eq
#print axioms LinnikCGLCov.integral_gstar_le
#print axioms LinnikCGLSig2.sum_psi_norm_Phi_sq_le
#print axioms LinnikCGLSig2.norm_S2_le
#print axioms LinnikCGLFtil.integral_S2_le
#print axioms LinnikCGLFtil.sum_psi_norm_Phi_sq_le_ftil
#print axioms LinnikCGLJtil.sum_psi_norm_Phi_sq_le_J
#print axioms LinnikCGLJtil.sum_integral_Phi_le
#print axioms LinnikCGLTail.sum_integral_Phi_tail_le
#print axioms LinnikCGLTail.setIntegral_ga_tail_le
#print axioms LinnikCGLL82.lemma82_explicit
#print axioms LinnikCGLConst.sum_gw_le
#print axioms LinnikCGLConst.KX_le
#print axioms LinnikCGLForm.term2_parts
#print axioms LinnikCGLForm.lemma82_form
#print axioms LinnikCGLFtilP.integral_ftil_sq_le
#print axioms LinnikCGLFtilP.Lam_le
#print axioms LinnikCGLP81.cglp81
#print axioms LinnikCGLHBPos.dsum_le
#print axioms LinnikCGLHBPos.shat_sq_le
#print axioms LinnikCGLHBLen.cqU_mul_sig_le
#print axioms LinnikCGLHBLen.sig_le_lengthen
#print axioms LinnikCGLRefl0.reflect_gram0
#print axioms LinnikCGLRefl0.norm_gram_le0
#print axioms LinnikCGLHBRefl.sum_gram_sq_le
#print axioms LinnikCGLHBRefl.sig_le_refl
#print axioms LinnikCGLHBIter.caseB
#print axioms LinnikCGLHBIter.sig_bound
#print axioms LinnikCGLHB101.cglt101
#print axioms LinnikCGLHB101.cgls3
#print axioms LinnikCGLHB101.prop31
#print axioms LinnikCGLDensity.cglDensity
#print axioms LinnikCGLContinuation.eqOn_LFunction
#print axioms LinnikCGLContinuation.exists_continuation
#print axioms LinnikCGLContinuation.cglDensity_of_continuation
#print axioms LinnikCGLSteps.charDensity_s0
#print axioms LinnikCGLSteps.charDensity_s29
#print axioms LinnikCGLSteps.charDensity_inT
#print axioms SieveCurve7D.counts_7d
#print axioms SieveRough.shareBox
#print axioms SieveAd.count_of_large
#print axioms SieveAd.count_large_bd
#print axioms SieveAd.count_bd
#print axioms SieveAd.count_large_pr
#print axioms SieveAd.count_pr
/- The Linnik paper's Theorem 1.1, at `21/10` (`papers/linnik-exponent/main.tex`, Sections 8 to 10): the declarations
of its claims table (Appendix A, second block) that no line above prints, in the table's order by name. The others
of that block are printed above: the resonant window and its steps, the leaves' estimate and the tests' soundness.
The theorem, its corollary in number and its certificate's bound and parts (`Linnik21000.linnik_21000`,
`Linnik21000.tree21000`, `Linnik21000.part21000`) are printed by `CheckLinnik.lean`, which builds the certificate. -/
#print axioms LinnikCGLStep.charDensity_cglGen
#print axioms SieveAd.altFDYH
#print axioms SieveAd.altFDYH_sound
#print axioms SieveAd.bd_flipCostDYH
#print axioms SieveAd.bd_flip_core_pos
#print axioms SieveAd.bd_flip_pos
#print axioms SieveAd.chkIRCH
#print axioms SieveAd.chkIRFH
#print axioms SieveAd.chkIRFY
#print axioms SieveAd.chkIRY
#print axioms SieveAd.cof_facts
#print axioms SieveAd.evIF_froz_gen
#print axioms SieveAd.evIF_froz_genC
#print axioms SieveAd.evIF_froz_res
#print axioms SieveAd.evIF_froz_resTCH
#print axioms SieveAd.evIF_froz_resTY
#print axioms SieveAd.evI_resCEH
#print axioms SieveAd.evI_resEH
#print axioms SieveAd.evI_resYE
#print axioms SieveAd.evJ_fill_core3
#print axioms SieveAd.evJ_two_core3
#print axioms SieveAd.flipCostBYH
#print axioms SieveAd.frozCof_facts
#print axioms SieveAd.leavesE
#print axioms SieveAd.pr_of_partDYH
#print axioms SieveAd.resTestsFYH
#print axioms SieveAd.rulesMP
#print axioms SieveAd.rules_frozResYH
#print axioms SieveAd.solveMDYH_sound
#print axioms SieveLeafSplit.large_leaves_le3
#print axioms SieveLeafTwo.LeafZoneX
#print axioms SieveLeafTwo.zone_leafX
#print axioms SieveLeafZoneX.leafXR
#print axioms SieveResTest.binOK_of
#print axioms SieveResTest.lv_bound
#print axioms SieveResTest.resXH_hs
#print axioms SieveResTest.resYH_eq
#print axioms SieveResTest.resY_room
#print axioms SieveResTest.resY_sound
#print axioms SieveResTest.two_corner
#print axioms SieveTypeIIHM.FullEst
#print axioms SieveTypeIIHM.LeafZone
#print axioms SieveTypeIIHM.ResBinOK
#print axioms SieveTypeIIHM.ResBox
#print axioms SieveTypeIIHM.ResBoxT
#print axioms SieveTypeIIHM.ResCond
#print axioms SieveTypeIIHM.SqExp4
#print axioms SieveTypeIIHM.ZoneOK4
#print axioms SieveTypeIIHM.bin_bound_two4
#print axioms SieveTypeIIHM.card_fiber_le_pow
#print axioms SieveTypeIIHM.chain_res_cofG
#print axioms SieveTypeIIHM.chain_res_gen
#print axioms SieveTypeIIHM.fullEst_of_tight
#print axioms SieveTypeIIHM.full_res_bound
#print axioms SieveTypeIIHM.resBox_of_tight
#print axioms SieveTypeIIHM.sum_bin_four_le
#print axioms SieveTypeIIHM.sum_chars_dp_four_le
#print axioms SieveTypeIIHM.twoBound4
#print axioms SieveTypeIIHM.zonePiece4_HE
#print axioms SieveTypeIIHM.zonePiece4_OE
#print axioms SieveTypeIIHM.zonePiece4_OO
#print axioms SieveTypeIIHM.zonePiece4_of_ends
#print axioms SieveCurve7D.g7d_le_lin
#print axioms LinnikG7.charDensity_g7d
#print axioms LinnikG7.linnik_g7d
#print axioms LinnikDetect.LSeries_aXχ
#print axioms LinnikDetect.detect_identityχ
#print axioms LinnikDetect.dichotomy
#print axioms LinnikDensity.class1_count
#print axioms LinnikDensity.class2_count
#print axioms LinnikDensity.count_nontrivial
#print axioms LinnikDensity.charDensity_of_LBound
#print axioms LinnikDensity.charDensity_of_critBound
#print axioms LinnikDensity.linnik_of_critBound
#print axioms LinnikDensity.LFunction_split
#print axioms LinnikDensity.norm_LFunction_half_le
#print axioms LinnikDensity.critBoundχ_half
#print axioms LinnikDensity.linnik_four
#print axioms LinnikFE.rootNumber_inv
#print axioms LinnikFE.rootNumber_mul_inv
#print axioms LinnikFE.norm_rootNumber
#print axioms LinnikFE.norm_Gamma_mul_sin_le
#print axioms LinnikFE.norm_LFunction_one_sub_le
#print axioms LinnikLindelof.norm_LFunction_le_zeta32
#print axioms LinnikLindelof.inv_norm_LFunction_le_zeta32
#print axioms LinnikLindelof.logDeriv_le_interp
#print axioms LinnikLindelof.lindelof
#print axioms LinnikSubconvex.primitive_bound
#print axioms LinnikSubconvex.prod_primeFactors_le
#print axioms LinnikSubconvex.critBoundχ
#print axioms LinnikSubconvex.linnik_seventeen_sixths
#print axioms MertensChi.LSeries_fχμ
#print axioms MertensChi.norm_sum_le_of
#print axioms MertensChi.norm_sum_le
#print axioms MertensChi.isBigO
#print axioms ShortCharSums.norm_sum_le
#print axioms ShortCharSums.norm_sum_le_rpow
#print axioms ShortCharSums.norm_sum_le_mul
#print axioms ShortCharSums.card_squares_sub_le
#print axioms LeastPrimitiveRoot.norm_sum_primRoot_sub_le
#print axioms LeastPrimitiveRoot.exists_prime_primRoot_le
#print axioms LeastPrimitiveRoot.exists_prime_primRoot_le_rpow
#print axioms LeastPrimitiveRoot.exists_prime_primRoot_le_rpow_prime
#print axioms LeastPrimitiveRoot.exists_prime_primRoot_le_rpow_pow
#print axioms LeastPrimitiveRoot.exists_prime_primRoot_le_safe
#print axioms LucasWitness.prime_iff_exists_lucas_le_rpow
#print axioms LucasWitness.prime_iff_exists_lucas_le_safe
#print axioms CyclotomicFrobenius.closure_frob_eq_top
#print axioms CyclotomicFrobenius.exists_frob_generator
#print axioms MillerTest.strongProbablePrime_of_prime
#print axioms MillerTest.exists_witness_le
#print axioms MillerTest.prime_iff_forall_strongProbablePrime
#print axioms LinnikGamma.norm_gammaFactor_ratio_le
#print axioms LinnikGamma.verticalIntegral_sub_eq
#print axioms LinnikGamma.afe
#print axioms LinnikFourth.norm_LFunction_four_le
#print axioms LinnikFourth.sum_norm_Pd_sq_le
#print axioms LinnikFourth.afeJ_split
#print axioms LinnikFourth.sum_norm_afeD_sq_le
#print axioms LinnikFourth.fourth_moment_primitive
#print axioms LinnikFourth.fourth_moment
#print axioms LinnikIngham.class2_count_ingham
#print axioms LinnikIngham.count_nontrivial_ingham
#print axioms LinnikIngham.charDensity_ingham
#print axioms LinnikIngham.linnik_thirtysix_thirteenths
#print axioms LinnikPower.card_divisors_le
#print axioms LinnikPower.pv_pow
#print axioms LinnikPower.hm_duality
#print axioms LinnikOffDiag.left_line
#print axioms LinnikOffDiag.norm_offK_le
#print axioms LinnikHuxley.power_count
#print axioms LinnikHuxley.class2_count_small
#print axioms LinnikHuxley.class1_huxley
#print axioms LinnikHuxley.count_huxley
#print axioms LinnikHuxley.charDensity_huxley
#print axioms LinnikHuxley.linnik_eighty_seven_thirty_fifths
#print axioms LinnikReflect.LFunction_eq_reflect
#print axioms LinnikReflect.hm_duality_W
#print axioms LinnikReflect.norm_hTerm_le_reflect
#print axioms LinnikReflect.huxley_core
#print axioms LinnikReflect.pair_kernel_one
#print axioms LinnikReflect.pair_kernel_two
#print axioms LinnikReflect.pair_sum_pointwise
#print axioms LinnikReflect.kernel_sum_le
#print axioms LinnikReflect.huxley_large_values
#print axioms LinnikTwelve.block_bin_hux
#print axioms LinnikTwelve.count_middle_c10
#print axioms LinnikTwelve.term1_le
#print axioms LinnikTwelve.term2_le
#print axioms LinnikTwelve.class1_twelve
#print axioms LinnikTwelve.count_twelve_fifths
#print axioms LinnikTwelve.charDensity_twelve_fifths
#print axioms LinnikTwelve.linnik_twelve_fifths
#print axioms LinnikMoment.moment_three
#print axioms LinnikMoment.moment_three_chars
#print axioms LinnikMoment.refined_moment
#print axioms LinnikMoment.refined_moment_cube
#print axioms LinnikMoment.refined_moment_chars
#print axioms LinnikGRH.charDensity_two_of_GRH
#print axioms LinnikGRH.linnik_two_of_GRH
#print axioms ShortPrimesHalfPlane.zeroFreeXi_of_halfplane
#print axioms LinnikWeylBridge.weylBound_of_PYWeyl

/- Primes in almost all reduced classes (`LinnikAlmostAll`), the classical deduction in mean square: from a density
estimate `CharDensity A B C`, all the reduced classes mod `q` but `Kφ(q)q^{−c}` hold a prime `p ≤ Kq^{A/2+η}`. Under
GRH the exponent is `1 + η`; from the curve `g7d` it is `11667/10000 + η`, CONDITIONAL on the half-plane and on Chen,
Gupta and Li's Proposition 3.1. Under GRH, a bound of Turán's type: all classes but `Kq^{1−δ+η}` hold a prime
`p ≤ Kq^{1+δ}`, `0 < δ ≤ 1`. These hold for almost all classes, not every class; each is named in
`formalisations/README.md`. -/
#print axioms LinnikAlmostAll.sum_norm_sq_eq
#print axioms LinnikAlmostAll.card_bad_le
#print axioms LinnikAlmostAll.error_sq_le
#print axioms LinnikAlmostAll.almostAll_of_charDensity
#print axioms LinnikAlmostAll.almostAll_one_of_GRH
#print axioms LinnikAlmostAll.almostAll_one
#print axioms LinnikAlmostAll.almostAll_g7d
#print axioms LinnikAlmostAll.almostAll_turan

/- Results that no paper uses and nothing else printed here uses, kept for their own sake: each is named in
`formalisations/` (`scripts/dead_code.py`). -/
#print axioms BallTower.ballVol_lt_five
#print axioms BallTower.sphereArea_lt_seven
#print axioms BallTower.completing_factor_unique
#print axioms BohrJoins.completed_eq_sphereArea_bohr
#print axioms BohrJoins.shell_radii_tendsto
#print axioms BohrJoins.shell_unconditional
#print axioms BohrJoins.zero_pair_of_not_RH
#print axioms BohrJoins.shell_eleven_twelfths
#print axioms CubeBall.cube_distortion
#print axioms CubeBall.exists_unit_seq_tendsto_inner
#print axioms CubeBall.isEmpty_homeomorph_ball_hilbertCube
#print axioms CubeBall.line_inside_cube_not_in_ell2
#print axioms CubeBall.no_isometry_cube
#print axioms CubeBall.norm_zCube_eq_one_iff
#print axioms CubeBall.tendsto_ball_div_cube
#print axioms CubeBall.tendsto_inner_ellUnit
#print axioms CubeBall.vLp_mem_sphere_iff
#print axioms Orthogonality.pythagoras_lpGauge_iff
#print axioms Orthogonality.tendsto_mean_sq_norm_primeSum
#print axioms Eis.quadR_neg_one
#print axioms Eis.quad_recip
#print axioms Eis.kub_int
#print axioms Eis.kub2_mul
#print axioms Eis.summable_eisTerm
#print axioms Eis.eis1_slAct
#print axioms QuadIdeals.trichotomy
#print axioms VinoRec.vmvt_weak
#print axioms WeilForm.rh_of_relgap
#print axioms HalfPlaneJoins.QK3_rate_eleven_twelfths
#print axioms HalfPlaneJoins.chi3_rate_eleven_twelfths

/- Criteria for RH and GRH: Weil's for `ζ` and its forms, the library's own, those for Dirichlet and Dedekind
`L`-functions, Pólya's, and the sphere of the Bohr vectors. -/
#print axioms AngularFamily.rh_of_member_zero
#print axioms CrossCriteria.rh_of_liouville_theta
#print axioms Dedekind4.rh_grh_iff_QK_subexp
#print axioms Dedekind4.rh_grh_iff_QK_twins
#print axioms Dedekind4.rh_grh_of_member_zero
#print axioms PsiOmega.grh_iff_QC_subexp
#print axioms PsiOmega.grh_iff_QC_subexp_all
#print axioms PsiOmega.grh_iff_QC_subexp_chi4
#print axioms PsiOmega.grh_iff_twins_chi3
#print axioms PsiOmega.grh_iff_twins_chi4
#print axioms PsiOmega.grh_iff_twins_chi8
#print axioms PsiOmega.rh_of_liouville_bound
#print axioms PsiOmega.rh_of_polya
#print axioms WeilForm.line_of_RH
#print axioms WeilForm.line_of_weil_twins
#print axioms WeilForm.rh_iff_lam_subexp
#print axioms WeilForm.rh_iff_twins_subexp
#print axioms WeilForm.rh_of_D_and_realRooted
#print axioms WeilForm.rh_of_D_and_realRooted_final
#print axioms WeilForm.rh_of_D_and_realRooted_proved
#print axioms WeilForm.rh_of_Xi_params
#print axioms WeilForm.rh_of_dodging
#print axioms WeilForm.rh_of_dodging_final
#print axioms WeilForm.rh_of_eventually_simple
#print axioms WeilForm.rh_of_groundStates_dodging
#print axioms WeilForm.rh_of_ground_states
#print axioms WeilForm.rh_of_hypConv_top
#print axioms WeilForm.rh_of_no_crossing
#print axioms WeilForm.rh_of_pairing_and_realRooted
#print axioms WeilForm.rh_of_parity_gap
#print axioms WeilForm.rh_of_prime_side
#print axioms WeilForm.rh_of_prime_side_cross
#print axioms WeilForm.rh_of_realRooted_limit
#print axioms WeilForm.rh_of_simple_ground_states
#print axioms WeilForm.rh_of_simple_ground_states'
#print axioms WeilForm.rh_of_weil
#print axioms WeilForm.rh_of_weil_twins
#print axioms WeilForm.weil_criterion_finite
#print axioms WeilForm.weil_criterion_zeta
#print axioms WeilTwinGeneral.grh_iff_twins_chi7
#print axioms WeilTwinGeneral.line_of_twins_g
#print axioms WeilTwinGeneral.rh_grh_iff_QKχ_twins
#print axioms WeilTwinGeneral.rh_grh_iff_twins_Q3
#print axioms WeilTwinGeneral.rh_grh_iff_twins_Q4
#print axioms WeilTwinGeneral.rh_grh_iff_twins_Q7
#print axioms WeilTwinGeneral.rh_grh_iff_twins_Q8
#print axioms WeilTwinGeneral.rh_iff_twins_box
#print axioms WeilTwinGeneral.rh_iff_twins_concave
#print axioms WeilTwinGeneral.rh_iff_twins_realRooted
#print axioms BohrSphere.riemannHypothesis_iff_mem_sphere
#print axioms BohrSphere.riemannHypothesis_iff_tendsto

/- The Weil form of `ζ`: the bounds for its ground energies, the uniqueness of its ground state at small supports,
its negative index, and the structure of its ground states. -/
#print axioms WeilForm.first_failure
#print axioms WeilForm.lam_fails_exponentially
#print axioms WeilForm.lam_decay_uncond
#print axioms WeilForm.lamO_decay_uncond
#print axioms WeilForm.lam2_decay_uncond
#print axioms WeilForm.lam_dexp
#print axioms WeilForm.lamO_dexp
#print axioms WeilForm.lam2_dexp
#print axioms Kaiser.lam_kaiser
#print axioms HalfPlaneJoins.lam_prefactor_eleven_twelfths
#print axioms HalfPlaneJoins.weil_rate_eleven_twelfths
#print axioms WeilForm.groundState_energy_ge
#print axioms WeilForm.groundState_unique_035
#print axioms WeilForm.groundState_unique_below_log2
#print axioms WeilForm.groundState_unique_of_gap
#print axioms WeilForm.simpleGround_of_gap
#print axioms WeilForm.simple_of_pole_overlap
#print axioms WeilForm.pole_overlap_identity
#print axioms WeilForm.weilQg_ge_twentieth_all
#print axioms WeilForm.weilQ0_abs_le
#print axioms WeilForm.weilQ_symbol
#print axioms WeilForm.bil_zero_sum
#print axioms WeilForm.negIndex_eq_quadruples
#print axioms WeilForm.negDirections_unbounded
#print axioms WeilForm.exists_offline_of_neg_C2
#print axioms WeilForm.finrank_le_offline_zeta
#print axioms WeilForm.finrank_le_quadruples_C2
#print axioms WeilForm.theoremD
#print axioms WeilForm.chain_top_zeros
#print axioms WeilForm.zeros_real_or_imag'
#print axioms WeilForm.simple_iff_no_flat
#print axioms WeilForm.simple_not_flat
#print axioms WeilForm.simple_iff_no_green_pair
#print axioms WeilForm.degenerate_flat_fourier
#print axioms WeilForm.not_simple_iff_secular
#print axioms WeilForm.first_degeneracy_036
#print axioms WeilForm.hypConv_of_D
#print axioms WeilForm.pinned_zeta
#print axioms WeilForm.pinned_unconditional_zero
#print axioms WeilForm.realRooted_of_ae_concaveOn
#print axioms WeilForm.ghat_curvature
#print axioms WeilForm.exists_groundStates
#print axioms PsiOmega.QC_fails_rate
#print axioms PsiOmega.twins_rate_chi4
#print axioms WeilTwinGeneral.twins_rate_realRooted
#print axioms Dedekind4.QC_chi4_littleO
#print axioms Dedekind4.QK_littleO
#print axioms Dedekind4.QK_nonneg_of_member_zero

/- `ψ(x) − x` and `M(x)` are `Ω±(x^θ)` for every `θ < 1/2`, and the prime races mod 3, 4, 7 and 8; the Hadamard
product of `L(s, χ₋₄)`, and `ζ·L(χ₋₄)` as the radial member of the angular family. -/
#print axioms PsiOmega.psi_omega_half
#print axioms PsiOmega.mertens_omega_half
#print axioms PsiOmega.race_three_half
#print axioms PsiOmega.race_four_half
#print axioms PsiOmega.race_eight_half
#print axioms WeilTwinGeneral.race_seven_half
#print axioms PsiOmega.hadamard_chi4
#print axioms AngularFamily.member_zero_eq

/- The ideals of `ℤ[ω]` of prime-power norm; Heath-Brown's Lemmas 2 and 10 in general form; Kubota's `θ` is
nonzero and automorphic on `Γ_2`. -/
#print axioms Eis.card_ofNorm_inert
#print axioms Eis.card_ofNorm_split
#print axioms Eis.card_ofNorm_three
#print axioms Eis.fBound_gcd
#print axioms Eis.fBound_sep
#print axioms Eis.thetaL_ne_zero
#print axioms Eis.isAut_thS_Gam2

/- R. Li's primes in short intervals at `θ = 21/40`, in progress (`formalisations/short-intervals.md`): the lower
bound for primes from loss bounds on the certificate's root cells, the certificate's decisions, the node lemmas that
check a cell's certificate in parts, and the lower bound from the 204 cells' certificates. -/
#print axioms ShortSieveThree.primes_of_cells
#print axioms ShortSieveCert.Sound.OK_of_out
#print axioms ShortSieveCert.Sound.cut_lt
#print axioms ShortSieveCert.Sound.cut_ge
#print axioms ShortSieveCert.Sound.asym_of_tii
#print axioms ShortSieveCert.Sound.asym_of_g2
#print axioms ShortSieveCert.Sound.buch
#print axioms ShortSieveCert.count_cons_of_implied
#print axioms ShortSieveCert.itemsOK_std
#print axioms ShortSieveCert.buchRows_std
#print axioms ShortSieveDrop.count_le_drop1
#print axioms ShortSieveDrop.count_le_drop2
#print axioms ShortSieveBuch.count_buchstab
#print axioms ShortSieveBuch.count_rev
#print axioms ShortSieveTypeI.abs_count_sub_le_typeI
#print axioms ShortSieveTree.OK_sub
#print axioms ShortSieveTree.OK_of_asym
#print axioms ShortSieveTree.OK_mono
#print axioms ShortSieveTree.count_split
#print axioms ShortSieveCert.OK_of_split
#print axioms ShortSieveCert.CondsOK.split
#print axioms ShortSieveCert.StdInv.cons
#print axioms ShortSieveCert.Sound.OK_of_dec
#print axioms ShortSieveCert.Sound.std_child
#print axioms ShortSieveCert.StdInv.child
#print axioms ShortSieveCert.CondsOK.child
#print axioms ShortSieveCert.Sound.OK_of_drop
#print axioms ShortSieveCert.omegaC_le_omUpK
#print axioms ShortSieveCert.Sound.OK_of_rev
#print axioms ShortSieveCert.Sound.rev_child
#print axioms ShortSieveCert.StdInv.rev
#print axioms ShortSieveCert.CondsOK.rev
#print axioms ShortSieveCert.StdInv.inv
#print axioms ShortSieveCert.RevInv.inv
#print axioms ShortSieveCert.Inv.cons
#print axioms ShortSieveCert.Sound.OK_of_decL
#print axioms ShortSieveCert.Sound.last_child
#print axioms ShortSieveCert.Inv.last
#print axioms ShortSieveCert.CondsOK.last
#print axioms ShortSieveCert.itemsOK_last
#print axioms ShortSieveCert.count_swap
#print axioms ShortSieveCert.Sound.swap
#print axioms ShortSieveCert.Inv.swap
#print axioms ShortSieveCert.CondsOK.swap
#print axioms ShortSieveCert.itemsOK_swap
#print axioms ShortSieveCert.itemsOK_rev
#print axioms ShortSieveCert.Sound.OK_of_drop2
#print axioms ShortSieveCert.cell_eq_std
#print axioms ShortSieveCert.Sound.cell
#print axioms ShortSieveCert.StdInv.cell
#print axioms ShortSieveCert.CondsOK.cell
#print axioms ShortSieveChain.chainSum_split
#print axioms ShortSieveChain.decSum_le
#print axioms ShortSieveChain.sum_filter_strictAnti
#print axioms ShortSieveCert.dpRun_sound
#print axioms ShortSieveCert.evLe_rbG
#print axioms ShortSieveCert.Sound.OK_of_dropC
#print axioms ShortSieveCert.chainDP_sound
#print axioms ShortSieveChain.sum_le_two_chains
#print axioms ShortSieveCert.Sound.OK_of_drop2Q
#print axioms ShortSieveCert.Sound.OK_of_drop2C
#print axioms ShortSieveCert.chainTwo_sound
#print axioms ShortSieveCert.run_sound
#print axioms ShortSieveCert.primes_of_certs
#print axioms ShortSieveCert.run_up_of
#print axioms ShortSieveCert.run_comb_of
#print axioms ShortSieveCert.run_split_of
#print axioms ShortSieveCert.run_cut_of
#print axioms ShortSieveCert.run_dec_std_of
#print axioms ShortSieveCert.run_dec_two_of
#print axioms ShortSieveCert.run_rev_std_of
#print axioms ShortSieveCert.run_swap_of
#print axioms ShortSieve525.primes_525

/- Bridges to other parts of number theory and to physics, each named in `formalisations/`: the small primes generate
`(ℤ/qℤ)ˣ`, and the least `k`-th power non-residue, from the half-plane; Gauss's class number problem with an explicit
bound; the Madelung constant of the square lattice, from Jacobi's two-square theorem. -/
#print axioms SmallPrimes.exists_prime_not_mem
#print axioms SmallPrimes.closure_primes_eq_top
#print axioms SmallPrimes.exists_prime_not_pow
#print axioms ClassNumberBound.abs_discr_le
#print axioms Madelung.lseries_coeff
#print axioms Madelung.differentiableOn_rhs

/- More bridges, each named in `formalisations/`: integer points in balls and `L(1, χ₋₄) = π/4` from them; the local
densities of sums of two and four squares; Hasse's bound for the curves `y² = x³ + D`, whose Frobenius is an
Eisenstein integer, and for every elliptic curve over a finite field of odd characteristic, by Manin's proof, with the
Riemann hypothesis for it in every degree from the lattice of Manin's twist; Bohr's torus; Landau's theorem for
Dirichlet series with nonnegative coefficients; the band `1/12 ≤ Re ρ ≤ 11/12` for every Dirichlet `L`-function, and the
twin-form rates at `11/12`; the Paley graph's eigenvalues `(−1 ± g)/2` and its spectral gap, from the Gauss sum `g`. -/
#print axioms BallTower.count_div_pow_tendsto_ballVol
#print axioms BallTower.counted_volume_max_five
#print axioms AngularResidue.residue_angular
#print axioms AngularResidue.LFunction_chi4_one
#print axioms LocalTeeth.card_two_sq
#print axioms LocalTeeth.card_four_sq
#print axioms LocalTeeth.teeth_mod_prime
#print axioms HasseEisenstein.card_points_of_mod_three_eq_two
#print axioms HasseEisenstein.exists_eisenstein_trace
#print axioms HasseEisenstein.abs_trace_le
#print axioms ManinHasse.pdeg_add_add_pdeg_sub
#print axioms ManinHasse.pdeg_P1_sub_P0
#print axioms ManinHasse.trace_sq_le
#print axioms ManinHasse.abs_trace_le
#print axioms ManinHasse.pdeg_parallelogram
#print axioms ManinHasse.gram_nonneg
#print axioms ManinHasse.toeplitz_nonneg
#print axioms ManinHasse.trace_two_ge
#print axioms WeilFF.posDef_iff
#print axioms WeilFF.posDef_iff_bdd
#print axioms WeilFF.countKernel_posDef_iff
#print axioms WeilFF.norm_eq_sqrt_of_bound
#print axioms WeilFF.posDef_of_real
#print axioms PurityTest.dvd_necklace
#print axioms PurityTest.card_Y
#print axioms PurityTest.zeta_functional_equation
#print axioms PurityTest.euler_product
#print axioms PurityTest.not_posDef
#print axioms PurityTest.posDef_elliptic
#print axioms PurityTest.card_ne_countY
#print axioms PurityRational.functional_equation
#print axioms PurityRational.euler_product
#print axioms PurityRational.xiP1_zP1
#print axioms PurityRational.exists_zero_re_ne_one
#print axioms PurityRational.not_posDef
#print axioms PurityRational.not_posDef_kerG
#print axioms PurityRational.not_posDef_gauss
#print axioms PurityPsi.kerP1_inv
#print axioms PurityPsi.kerP1_explicit
#print axioms PurityPsi.not_posDef_psi
#print axioms PurityQuaternion.not_posDef_of_re_ne
#print axioms PurityQuaternion.xiQ_poleQ
#print axioms PurityQuaternion.not_posDef_quaternion
#print axioms PurityTwins.explicit_formula
#print axioms PurityTwins.rate_iff
#print axioms PurityTwins.rate_iff_zeta
#print axioms PurityTwins.not_subexp
#print axioms PurityTwins.rh_iff_rate_one
#print axioms PurityLadder.Qk_one
#print axioms PurityLadder.explicit_formula_k
#print axioms PurityLadder.rate_iff_k
#print axioms PurityLadder.rate_iff_zeta_k
#print axioms PurityLadder.not_subexp_k
#print axioms PurityLadder.rh_iff_rate_k
#print axioms JacobiFourSquares.jtp
#print axioms JacobiFourSquares.jacobi_cube
#print axioms JacobiFourSquares.theta_pow_four
#print axioms JacobiFourSquares.r4_zero
#print axioms JacobiFourSquares.r4_eq
#print axioms TwoVariableZeta.functional_equation
#print axioms TwoVariableZeta.differentiableAt
#print axioms TwoVariableZeta.hasMellin
#print axioms TwoVariableZeta.Z_one
#print axioms TwoVariableZeta.Z_four
#print axioms TwoVariableZetaPurity.Z_four_eq
#print axioms TwoVariableZetaPurity.Z_four_zP1
#print axioms TwoVariableZetaPurity.exists_zero_re_ne_two
#print axioms TwoVariableZetaTwo.Z_two
#print axioms TwoVariableZetaTwo.Z_two_eq
#print axioms TwoVariableZetaTwo.Z_two_eq_zero_iff
#print axioms TwoVariableZetaTwo.rh_two_iff
#print axioms TwoVariableZetaTwo.rh_two_iff_QK_twins
#print axioms EpsteinHexagonal.rQ_eq
#print axioms EpsteinHexagonal.lseries_rQ
#print axioms EpsteinHexagonal.hasSum_thetaQ
#print axioms EpsteinHexagonal.thetaQ_inv
#print axioms EpsteinHexagonal.LambdaQ_one_sub
#print axioms EpsteinHexagonal.differentiableAt_LambdaQ
#print axioms EpsteinHexagonal.LambdaQ_eq_of_one_lt_re
#print axioms EpsteinHexagonal.LambdaQ_eq
#print axioms EpsteinHexagonal.LambdaQ_eq_zero_iff
#print axioms EpsteinHexagonal.rh_hex_iff
#print axioms EpsteinHexagonal.rh_hex_iff_twins
#print axioms EpsteinTwo.ι_surjective
#print axioms EpsteinTwo.rA_eq
#print axioms EpsteinTwo.rQ_eq
#print axioms EpsteinTwo.lseries_rQ
#print axioms EpsteinTwo.hasSum_thetaQ
#print axioms EpsteinTwo.thetaQ_inv
#print axioms EpsteinTwo.LambdaQ_one_sub
#print axioms EpsteinTwo.differentiableAt_LambdaQ
#print axioms EpsteinTwo.LambdaQ_eq_of_one_lt_re
#print axioms EpsteinTwo.LambdaQ_eq
#print axioms EpsteinTwo.LambdaQ_eq_zero_iff
#print axioms EpsteinTwo.rh_iff
#print axioms EpsteinTwo.rh_iff_twins
#print axioms EpsteinSeven.ι_surjective
#print axioms EpsteinSeven.isSquare_neg_seven_iff
#print axioms EpsteinSeven.rA_eq
#print axioms EpsteinSeven.rQ_eq
#print axioms EpsteinSeven.lseries_rQ
#print axioms EpsteinSeven.hasSum_thetaQ
#print axioms EpsteinSeven.thetaQ_inv
#print axioms EpsteinSeven.LambdaQ_one_sub
#print axioms EpsteinSeven.differentiableAt_LambdaQ
#print axioms EpsteinSeven.LambdaQ_eq_of_one_lt_re
#print axioms EpsteinSeven.LambdaQ_eq
#print axioms EpsteinSeven.LambdaQ_eq_zero_iff
#print axioms EpsteinSeven.rh_iff
#print axioms EpsteinSeven.rh_iff_twins
#print axioms EpsteinFlat.hasSum_theta
#print axioms EpsteinFlat.theta_inv
#print axioms EpsteinFlat.Lambda_one_sub
#print axioms EpsteinFlat.differentiableAt_Lambda
#print axioms EpsteinFlat.hasMellin_theta
#print axioms EpsteinFlat.hasSum_Lambda
#print axioms EpsteinFlat.Lambda_one
#print axioms EpsteinFlat.Lambda_sqrt_two
#print axioms EpsteinFlat.rh_one_iff
#print axioms EpsteinFlat.rh_sqrt_two_iff
#print axioms EpsteinFlat.Lambda_ofReal
#print axioms EpsteinFlat.tendsto_Lambda_re
#print axioms EpsteinFlat.le_Lambda_half
#print axioms EpsteinFlat.exists_zero_off_line
#print axioms EpsteinFlat.not_rh
#print axioms EpsteinFlat.exists_zero_fiftyEight
#print axioms EpsteinFlat.not_rh_fiftyEight
#print axioms XiReflection.xi_conj
#print axioms XiReflection.Xi_conj
#print axioms XiReflection.reflect_lt
#print axioms XiReflection.reflect_one
#print axioms XiReflection.reflect_xi
#print axioms XiReflection.reflect_xi_one
#print axioms XiReflection.abs_im_le_of_reflect
#print axioms XiReflection.rh_iff_reflect
#print axioms XiReflection.rh_iff_reflect_xi
#print axioms XiReflection.rh_iff_monotone
#print axioms XiReflection.rh_iff_logDeriv_pos
#print axioms WengRankTwo.weng_eq
#print axioms WengRankTwo.weng_one_sub
#print axioms WengRankTwo.wengNum_one_sub
#print axioms WengRankTwo.norm_xi_lt
#print axioms WengRankTwo.rh_wengNum
#print axioms WengRankTwo.rh_weng
#print axioms WengRankTwo.differenced_real
#print axioms PavlovFaddeev.scatteringMatrix_mul_one_sub
#print axioms PavlovFaddeev.completed_conj
#print axioms PavlovFaddeev.scatteringMatrix_conj
#print axioms PavlovFaddeev.completed_ne_zero_of_one_le_re
#print axioms PavlovFaddeev.completed_ne_zero_of_re_le_zero
#print axioms PavlovFaddeev.numerator_ne_zero
#print axioms PavlovFaddeev.denominator_zero_strip
#print axioms PavlovFaddeev.norm_scatteringMatrix_line
#print axioms PavlovFaddeev.tendsto_norm_scatteringMatrix
#print axioms PavlovFaddeev.pole_iff
#print axioms PavlovFaddeev.rh_iff_resonances_on_quarter
#print axioms PavlovFaddeev.rh_iff_poles_on_quarter
#print axioms ModEisenstein.summable_norm_term
#print axioms ModEisenstein.term_smul
#print axioms ModEisenstein.E_smul
#print axioms ModEisenstein.epstein_smul
#print axioms ModEisenstein.summable_norm_E
#print axioms ModEisenstein.zeta_mul_E
#print axioms ModEisenstein.E_eq_epstein
#print axioms ModEisenstein.integral_G
#print axioms ModEisenstein.integral_rpow_sq_add
#print axioms ModEisenstein.hasSum_integral_mul_add
#print axioms ModEisenstein.hasSum_integral_term
#print axioms ModEisenstein.integral_epstein
#print axioms ModEisenstein.zeta_ratio_beta
#print axioms ModEisenstein.constTerm_eq
#print axioms ModContinuation.theta_inv
#print axioms ModContinuation.Estar_one_sub
#print axioms ModContinuation.differentiableAt_Estar
#print axioms ModContinuation.differentiableOn_Estar
#print axioms ModContinuation.theta_smul
#print axioms ModContinuation.Estar_smul
#print axioms ModContinuation.Lambda_eq_epstein
#print axioms ModContinuation.Estar_eq
#print axioms ModContinuation.constTerm_Estar
#print axioms ModFD.volume_fd
#print axioms ModFD.volume_fd_diff_fdo
#print axioms ModFD.ae_tsum_indicator_fd
#print axioms ModFD.lintegral_fd_tsum_SL
#print axioms ModFD.lintegral_fd_tsum_coprime
#print axioms ModFD.lintegral_strip_im
#print axioms ModFD.lintegral_fd_tsum_coprime_im
#print axioms ModFD.lintegral_fd_tsum_nq
#print axioms ModFourier.theta_le_zero
#print axioms ModFourier.integral_mul_Λ₀
#print axioms ModFourier.integral_mul_Lambda
#print axioms ModFourier.differentiable_mellin_avgF
#print axioms ModFourier.integral_Estar
#print axioms ModFourier.differentiableAt_constTerm
#print axioms ModFourier.constTerm_Estar_all
#print axioms ModFourier.integral_ek_theta
#print axioms ModFourier.mellin_term
#print axioms ModFourier.integral_ek_Lambda
#print axioms ModFourier.fourierCoeff_Estar
#print axioms ModFourier.sum_D
#print axioms ModFourier.fourierCoeff_Estar_divisors
#print axioms ModFourier.Estar_periodic
#print axioms ModFourier.continuous_Estar_x
#print axioms ModFourier.norm_fourierCoeff_Estar_le
#print axioms ModFourier.summable_fourierCoeff_Estar
#print axioms ModFourier.hasSum_fourier_Estar
#print axioms ModFourier.hasSum_cos_Estar
#print axioms ModFourier.hasSum_fourier_Estar_explicit
#print axioms ModTruncation.integral_eq_coords
#print axioms ModTruncation.differentiableOn_integral
#print axioms ModTruncation.measurable_Estar
#print axioms ModTruncation.norm_Estar_sub_ct_le
#print axioms ModTruncation.exists_bound_EstarY
#print axioms ModTruncation.memLp_EstarY
#print axioms ModTruncation.integrable_EstarY_mul
#print axioms ModTruncation.differentiableOn_integral_EstarY
#print axioms ModMaassSelberg.integral_fd_tsum
#print axioms ModMaassSelberg.EstarY_eq_P
#print axioms ModMaassSelberg.integral_EstarY_mul_eq
#print axioms ModMaassSelberg.integrableOn_fS
#print axioms ModMaassSelberg.integral_fS
#print axioms ModMaassSelberg.integral_a0_H
#print axioms ModMaassSelberg.integral_EstarY_mul_region
#print axioms ModMaassSelberg.IY_cleared
#print axioms ModMaassSelberg.maass_selberg
#print axioms ModMaassSelberg.maass_selberg_diag
#print axioms ModMaassSelberg.memLp_EY
#print axioms ModMaassSelberg.maass_selberg_phi
#print axioms ModMaassSelberg.maass_selberg_phi_diag
#print axioms ModMaassSelberg.Estar_conj
#print axioms ModMaassSelberg.EstarY_conj
#print axioms ModMaassSelberg.EY_conj
#print axioms ModMaassSelberg.integral_norm_EY_sq_critical
#print axioms ModMaassSelberg.integral_norm_EY_sq_critical_re
#print axioms ModMaassSelberg.integral_norm_EY_sq
#print axioms ModMaassSelberg.integral_norm_EY_sq_re
#print axioms ModLaplacian.hk_ode
#print axioms ModLaplacian.Λ₀_eq_tsum
#print axioms ModLaplacian.Estar_eq_tsum
#print axioms ModLaplacian.tsum_boundary
#print axioms ModLaplacian.lap_Estar
#print axioms ModLaplacian.lap_Estar_div
#print axioms ModLaplacian.lap_E
#print axioms ModKronecker.besselK_half
#print axioms ModKronecker.hasSum_divisor_inv
#print axioms ModKronecker.log_norm_eta
#print axioms ModKronecker.hasSum_cos_one
#print axioms ModKronecker.Estar_sub_constTerm_one
#print axioms ModKronecker.completedRiemannZeta_two
#print axioms ModKronecker.continuous_Estar_sub_constTerm
#print axioms ModKronecker.tendsto_Estar_sub_pole
#print axioms ModKronecker.tendsto_Lambda_sub_pole
#print axioms ModKronecker.tendsto_E_sub_pole
#print axioms ModMasser.tsum_telescope
#print axioms ModMasser.hasSum_e2Summand_zetaW
#print axioms ModMasser.zetaW_half_eq_G2
#print axioms ModMasser.s2_tauPair
#print axioms ModMasser.hasDerivAt_kron_re
#print axioms ModMasser.hasDerivAt_kron_im
#print axioms ModMasser.wirtinger_kron
#print axioms ModMasser.s2_eq_wirtinger_kron
#print axioms ModLaxPhillips.LPData.Z_zero
#print axioms ModLaxPhillips.LPData.Z_add
#print axioms ModLaxPhillips.LPData.norm_Z_le
#print axioms ModLaxPhillips.LPData.adjoint_Z
#print axioms ModLaxPhillips.S0_eq
#print axioms ModLaxPhillips.differentiableAt_S0
#print axioms ModLaxPhillips.norm_S0_line
#print axioms ModLaxPhillips.S0_mul_one_sub
#print axioms ModLaxPhillips.S0_eq_zero_iff
#print axioms ModLaxPhillips.mem_resonances
#print axioms ModLaxPhillips.resonance_reflect
#print axioms ModLaxPhillips.rh_iff_resonances_quarter
#print axioms ModLaxPhillips.rh_iff_resonances_le_quarter
#print axioms ModLaxPhillips.maass_selberg_ineq
#print axioms ModLaxPhillips.norm_scatteringMatrix_le
#print axioms ModLaxPhillips.norm_S0_le
#print axioms ModLaxPhillips.e_mem_K
#print axioms ModLaxPhillips.Zstar_e
#print axioms ModLaxPhillips.norm_Zstar_e
#print axioms ModLaxPhillips.exp_le_norm_Z
#print axioms ModLaxPhillips.rh_iff_uniform_decay
#print axioms ModLaxPhillips.rh_iff_decay_le_quarter
#print axioms ModWavePackets.integral_cuspFn_Estar
#print axioms ModWavePackets.integral_cuspFn_EY
#print axioms ModWavePackets.memLp_wavePacket
#print axioms ModWavePackets.msKernel_eq
#print axioms ModWavePackets.integral_wavePacket_mul_conj
#print axioms XiReflectionBand.reflect_band
#print axioms XiReflectionBand.reflect_xi_band
#print axioms SquaresCongruences.hex_modEq
#print axioms SquaresCongruences.seven_modEq
#print axioms SquaresCongruences.two_modEq
#print axioms SquaresCongruences.r8_modEq
#print axioms SquaresCongruences.r4_mod_sixteen
#print axioms SquaresCongruences.odd_sigma_iff
#print axioms SquaresCongruences.sigma4_two_pow_mul
#print axioms SquaresCongruences.three_dvd_sigma
#print axioms SquaresCongruences.nine_dvd_sigma_three
#print axioms SquaresCongruences.seven_dvd_sigma_three
#print axioms SquaresCongruences.r4_three_mul_add_two
#print axioms SquaresCongruences.r8_mod_seven
#print axioms RamanujanCongruences.P_mul_E
#print axioms RamanujanCongruences.coeff_P_pow_eq_zero
#print axioms RamanujanCongruences.ramanujan_five
#print axioms RamanujanCongruences.ramanujan_seven
#print axioms RamanujanCongruences.coloured_two_five
#print axioms RamanujanCongruences.coloured_four_five
#print axioms RamanujanCongruences.coloured_four_seven
#print axioms RamanujanCongruences.coloured_six_seven
#print axioms RamanujanCongruences.coloured_three_nine
#print axioms CubicBinomial.sum_pow_mul_one_sub_pow
#print axioms CubicBinomial.mk_choose_eq
#print axioms CubicBinomial.choose_modEq_trace
#print axioms CubicBinomial.choose_modEq
#print axioms CubicBinomial.exists_rep
#print axioms RamanujanFamilies.not_isSquare_neg_three
#print axioms RamanujanFamilies.family_one
#print axioms RamanujanFamilies.family_three
#print axioms RamanujanFamilies.family_four
#print axioms RamanujanFamilies.family_six
#print axioms RamanujanFamilies.ramanujan_five_of_family
#print axioms RamanujanFamilies.ramanujan_seven_of_family
#print axioms RamanujanFamilies.coloured_seven_eleven
#print axioms RamanujanFamilies.coloured_eight_eleven
#print axioms RamanujanFamilies.coloured_five_eleven
#print axioms FermatCubicCount.card_cube_roots
#print axioms FermatCubicCount.card_eq_jacobiSum
#print axioms FermatCubicCount.card_eq_trace
#print axioms FermatCubicCount.card_eq
#print axioms FermatCubicCount.card_modEq
#print axioms FermatCubicCount.card_eq_of_mod_three_ne_one
#print axioms FermatCubicCount.card_infinity_eq
#print axioms FermatCubicCount.card_infinity_eq_of_mod_three_ne_one
#print axioms FermatCubicCount.card_proj_eq
#print axioms FermatCubicCount.card_proj_eq_of_mod_three_ne_one
#print axioms FermatCubicCount.abs_sub_le
#print axioms PaleyGap.mem_squares
#print axioms PaleyGap.paley_adj
#print axioms PaleyGap.chi_corr
#print axioms PaleyGap.two_smul_adjMatrix
#print axioms PaleyGap.jacobsthal_mul_self
#print axioms PaleyGap.adj_apply
#print axioms PaleyGap.adj_charVec
#print axioms PaleyGap.gauss_sq
#print axioms PaleyGap.gauss_eq_sqrt
#print axioms PaleyGap.eig_of_ne_zero
#print axioms PaleyGap.card_eig
#print axioms PaleyGap.inner_charVec
#print axioms PaleyGap.spectrum_adjMatrix
#print axioms PaleyGap.norm_jac
#print axioms PaleyGap.re_inner_adj_le
#print axioms PaleyGap.neg_le_re_inner_adj
#print axioms PaleyGap.norm_adj_le
#print axioms PaleyGap.isRegular
#print axioms PaleyGap.lap_eq
#print axioms PaleyGap.lap_const
#print axioms PaleyGap.re_inner_lap_ge
#print axioms PaleyGap.gap_pos
#print axioms PaleyGap.lap_eq_zero_iff
#print axioms PaleyGap.connected
#print axioms FourSquareTeeth.r4_two_pow_mul
#print axioms FourSquareTeeth.r4_pow_mul
#print axioms FourSquareTeeth.lseries_r4
#print axioms FourSquareTeeth.lseries_alt
#print axioms FourSquareTeeth.differentiableOn_rhs
#print axioms FourSquareResidue.latticeCount_four_sqrt
#print axioms FourSquareResidue.tendsto_sum_r4
#print axioms FourSquareResidue.residue_sigma4
#print axioms FourSquareResidue.riemannZeta_two_of_lattice
#print axioms SiegelFour.localCount_eq_card
#print axioms SiegelFour.localCount_succ
#print axioms SiegelFour.tendsto_delta
#print axioms SiegelFour.delta_odd
#print axioms SiegelFour.delta_two
#print axioms SiegelFour.siegel
#print axioms JacobiEightSquares.r8_zero
#print axioms JacobiEightSquares.r8_eq
#print axioms TwoVariableZetaEight.LSeries_f8
#print axioms TwoVariableZetaEight.Z_eight
#print axioms TwoVariableZetaEight.Z_eight_eq
#print axioms TwoVariableZetaEight.exists_zero_re_ne_four
#print axioms ArakelovRiemannRoch.riemann_roch
#print axioms ArakelovRiemannRoch.le_h0
#print axioms ArakelovRiemannRoch.tendsto_h0_atBot
#print axioms ArakelovRiemannRoch.tendsto_h0_sub_atTop
#print axioms ArakelovRiemannRoch.Z_eq_integral
#print axioms EightSquareResidue.latticeCount_eight_sqrt
#print axioms EightSquareResidue.tendsto_sum_r8
#print axioms EightSquareResidue.residue_f8
#print axioms EightSquareResidue.riemannZeta_four_of_lattice
#print axioms BallKernel.rh_iff_posDef
#print axioms BallKernel.kerK_explicit
#print axioms BallKernel.kerK_inv
#print axioms BallKernel.re_eq_zero_of_dense
#print axioms ManinHasse.frobenius_similitude
#print axioms ManinHasse.gram_orbit
#print axioms ManinHasse.gram_orbit_card
#print axioms ManinHasse.normSq_eq_of_similitude
#print axioms BallLattice.rh_iff_realization
#print axioms BallLattice.phi_single
#print axioms BallLattice.gram_shape
#print axioms BallLattice.re_eq_half_of_eigen
#print axioms BallLattice.not_discrete
#print axioms BallLattice.tendsto_norm_sub_of_smooth
#print axioms BallLattice.kerK_smooth
#print axioms BallCurve.rh_iff_curveRealization
#print axioms BallCurve.flow_inner
#print axioms BallCurve.flow_orbit
#print axioms BallCurve.flow_add
#print axioms BallCurve.continuousOn_kerK
#print axioms BallCurve.injective_kerK
#print axioms BallCurve.not_discrete
#print axioms BallCurve.continuous_of_mem_closure_span
#print axioms BallCurve.flow_continuous_closure
#print axioms BallCurve.flow_continuous_of_dense
#print axioms BallCurve.flow_continuous_model
#print axioms ZerosInfinite.infinite_ZIdx
#print axioms ZerosDense.not_linear
#print axioms BallHadamard.rh_iff_posDefH
#print axioms BallHadamard.rh_iff_realizationH
#print axioms BallHadamard.kerH_one
#print axioms BallHadamard.kerH_inv
#print axioms BallHadamard.not_smooth
#print axioms BallHadamard.unbounded_gaps
#print axioms BallPsi.kerH_explicit
#print axioms BallPsi.rh_iff_posDef_psi
#print axioms BallPsi.gram_explicit
#print axioms BallPsi.norm_sq_ge_of_dist
#print axioms BallPsi.orbit_lattice
#print axioms BallFlat.kerFlat_eq_integral
#print axioms BallFlat.gram_flat
#print axioms BallFlat.telescope
#print axioms BallFlat.norm_sq_lattice
#print axioms BallFlat.flat_pivot
#print axioms BallFlat.flatOrbit_pivot
#print axioms BallWeil.inter_one
#print axioms BallWeil.inter_mul
#print axioms BallWeil.two_deg_sub_selfInt
#print axioms BallWeil.form_eq_norm_sq
#print axioms BallWeil.rh_iff_form
#print axioms BallWeil.rh_iff_castelnuovo_severi
#print axioms BallWeil.rh_iff_hodge_index
#print axioms BallWeil.weil_bound
#print axioms BallWeil.rh_iff_weil_bound
#print axioms BallWeil.rh_of_pivots
#print axioms BallUnitary.weights_eq_zero
#print axioms BallUnitary.dil_apply
#print axioms BallUnitary.dil_add
#print axioms BallUnitary.dil_zpow
#print axioms BallUnitary.dil_single
#print axioms BallUnitary.not_wandering_zpow
#print axioms BallUnitary.not_wandering
#print axioms BallUnitary.Up_not_wandering
#print axioms BallUnitary.Up_eq_phi
#print axioms BallUnitary.Up_orbit
#print axioms BallUnitary.inner_orbit
#print axioms HodgeCounting.hodge_index
#print axioms HodgeCounting.rh_iff_counting
#print axioms HodgeCounting.CountingModel.riemannRoch_of_hilbertSamuel
#print axioms HodgeCounting.rh_iff_hilbertSamuel
#print axioms BallSlice.irrational_log_div
#print axioms BallSlice.dense_log_pair
#print axioms BallSlice.re_eq_zero_of_dense_set
#print axioms BallSlice.rh_iff_bound_pair
#print axioms BallSlice.rh_iff_two_three
#print axioms BallSlice.rh_iff_posDefOn_pair
#print axioms BallSlice.rh_iff_weil_bound_pair
#print axioms BallSlice.rh_iff_castelnuovo_severi_pair
#print axioms LonelyPrimes.lonely_iff
#print axioms LonelyPrimes.exists_lonely
#print axioms LonelyPrimes.lonely_pos
#print axioms LonelyPrimes.tendsto_lonely_ratio
#print axioms LonelyPrimes.lonely_ratio_pos
#print axioms LonelyJoins.isBigO_of_sub_half
#print axioms LonelyJoins.lonely_weight_isBigO_iff
#print axioms LonelyJoins.rh_iff_lonely_weight
#print axioms LonelyJoins.lonely_in_window
#print axioms BohrTorus.eq_zero_of_sum_log
#print axioms BohrTorus.tendsto_mean_character
#print axioms BohrTorus.sum_norm_sq_torus
#print axioms BohrTorus.prod_eq_iff_map_eq
#print axioms BohrTorus.agree_not_rigid
#print axioms BohrTorus.tendsto_mean_moment_rearrangements
#print axioms LandauLaplace.LSeries_landau
#print axioms LandauLaplace.LSeries_not_holomorphic_at_abscissa
#print axioms HalfPlaneJoins.LFunction_band_eleven_twelfths
#print axioms HalfPlaneJoins.chi4_rate_eleven_twelfths
#print axioms HalfPlaneJoins.chi8_rate_eleven_twelfths
#print axioms HalfPlaneJoins.QK4_rate_eleven_twelfths
#print axioms HalfPlaneJoins.QC_rate_eleven_twelfths
#print axioms HalfPlaneJoins.QKχ_rate_eleven_twelfths
#print axioms HalfPlaneJoins.realRooted_rate_eleven_twelfths

/- Kept with the bridges, each named in `formalisations/`: the invariant energy on `ℍ³`; Euler's constant to seven
digits; and Weil positivity at small supports from arb certificates, a conditional result, with the window form and
the linear algebra of its certificates. -/
#print axioms Eis.lintegral_energy_actP
#print axioms Eis.edens_automorphic
#print axioms Electron.eulerMascheroni_bounds
#print axioms WeilForm.weilQ_ge_pole
#print axioms WeilForm.weilQ_ge_prime
#print axioms WeilForm.weilQ_ge_prime3
#print axioms WeilForm.weilQg_ge_both
#print axioms CertInstances.weilQ_ge_of_cert'
#print axioms CertInstances.weilQ_ge_of_certP'
#print axioms WindowForm.posDef_of_cholesky
#print axioms WindowForm.gram_pos
#print axioms WindowForm.offline_negative
#print axioms WindowForm.quadruple_sum
#print axioms WindowForm.ghat_cos
#print axioms WindowForm.ghat_pole
#print axioms WindowForm.product_dd
#print axioms WindowForm.hasDerivAt_uA
#print axioms WindowForm.phi_u_trig
#print axioms WindowForm.basis_trig
#print axioms WeilForm.memLp_ind
#print axioms WeilForm.ind_mul_ind
#print axioms WeilForm.wP_zero
#print axioms WeilForm.log_three_le

/-! Weil positivity at half-support 1/2: the finite-mode certificates, the C^psi enclosure, coercivity on C¹
test functions and the ground state (see docs/weil-positivity-l05.md). -/
#print axioms ParityGround.parity_of_simple
#print axioms ShellSchur.nonneg_of_coupling
#print axioms ShellSchur.margin_of_coupling
#print axioms ShellSchur.chain_nonneg
#print axioms WeilCert.pos_of_cert
#print axioms WeilCert.L05_pos
#print axioms WeilCert.L07_pos
#print axioms WeilCert.L08_pos
#print axioms WeilTail.block_margin
#print axioms WeilTail.L05Tail.reduced_margin
#print axioms WeilTail.L05Tail.L05_even_pos
#print axioms WeilTailB.jP_bound
#print axioms WeilTailB.iP_bound
#print axioms WeilTailB.wψ_bound
#print axioms WeilTailB.βs_ge
#print axioms WeilTailB.sector_margin
#print axioms WeilTailB.even_margin
#print axioms WeilTailB.odd_margin
#print axioms WeilZhuRed.prime_coeff_L05
#print axioms WeilZhuRed.envelope
#print axioms WeilZhuRed.QF_ge_R
#print axioms WeilZhuRed.QF_even_pos
#print axioms WeilZhuRed.QF_odd_pos
#print axioms WeilPlanch.Psi_cont
#print axioms WeilPlanch.Psi_growth
#print axioms WeilPlanch.modePlancherel_of
#print axioms WeilPlanch.prime_sum_L05
#print axioms WeilPlanch.weilQ_eq_QF
#print axioms WeilPlanch.L05_even_weilQ
#print axioms WeilPlanch.L05_odd_QF
#print axioms WeilModes.rod_ibp
#print axioms WeilModes.pole_mode
#print axioms WeilModes.pole_bridge
#print axioms WeilModes.jP_decay
#print axioms WeilModes.modeDecay
#print axioms WeilModes.L05_even_final
#print axioms WeilModes.L05_odd_final
#print axioms WeilFourier.sL_orth
#print axioms WeilFourier.legT_orth
#print axioms WeilFourier.parseval
#print axioms WeilFourier.LF
#print axioms WeilFourier.LF_sec
#print axioms WeilFourier.modeOrth
#print axioms WeilFourier.acorr
#print axioms WeilFourier.L05_even
#print axioms WeilFourier.L05_odd
#print axioms WeilFourier.acorr_gen
#print axioms WeilArch.kerD
#print axioms WeilArch.archBridge
#print axioms WeilArch.L05_even
#print axioms WeilHead.even_chk
#print axioms WeilHead.odd_chk
#print axioms WeilHead.evenHead_of
#print axioms WeilHead.oddHead_of
#print axioms WeilHead.L05_even
#print axioms WeilHead.L05_odd
#print axioms WeilConst.beta_enc_even
#print axioms WeilConst.beta_enc_odd
#print axioms WeilConst.pole_enc_even
#print axioms WeilConst.pole_enc_odd
#print axioms WeilConst.L05_even
#print axioms WeilConst.L05_odd
#print axioms DigammaStirling.phiB_bounds
#print axioms DigammaStirling.digamma_stirling
#print axioms DigammaStirling.re_digamma_quarter
#print axioms CmBessel.cos_tay
#print axioms CmBessel.jP_s
#print axioms CmGlob.w_model
#print axioms CmWD.w_data
#print axioms CmMom.nu_err
#print axioms CmAsm.I_err
#print axioms CmFin.entry
#print axioms CmFin.cmEnc_even
#print axioms CmFin.cmEnc_odd
#print axioms CmFin.L05_even_uncond
#print axioms CmFin.L05_odd_uncond
#print axioms WeilOdd.weilQg_hx
#print axioms WeilOdd.L05_odd_weilQg
#print axioms WeilOdd.L05_odd_weilQ
#print axioms WeilCoer.normSq_hx
#print axioms WeilCoer.coer_hx
#print axioms LegSpan.poly_hx
#print axioms WeilCont.tendsto_weilQg
#print axioms WeilGen.coer
#print axioms WeilGen.pos
#print axioms WeilGen.coer_even
#print axioms WeilGen.pos_even
#print axioms GsGap.even_gap
#print axioms GsFourier.six_ibp
#print axioms GsFourier.plancherel
#print axioms GsTail.QF_eq
#print axioms GsTail.psi_upper
#print axioms GsTail.tail_bound
#print axioms GsUpper.trial_upper
#print axioms OddMargin2.odd_margin2
#print axioms GsMain.gap_general
#print axioms GsMain.gap_perp
#print axioms GsMain.odd_sector
#print axioms GsMain.v_upper
#print axioms GsMain.minmax2
#print axioms GsMain.v_testFn
#print axioms GsMain.ground_state
#print axioms GsMain.ground_state_testFn
#print axioms V3Log.log_three_mem
#print axioms V3Scale.weilQg_sc
#print axioms V3Zhu.QF3_ge
#print axioms V3Zhu.sector_margin3
#print axioms V3Bessel.jP_sX
#print axioms V3Bessel.jP_lip
#print axioms V3Asm.I3_err
#print axioms V3Fin.entry3
#print axioms V3Fin.c3Enc_even
#print axioms V3Fin.c3Enc_odd
#print axioms V3Pole.pole_mode_gen
#print axioms V3Pole.pole3_enc
#print axioms V3Main.even_sector
#print axioms V3Main.odd_sector
#print axioms V3Main.vprime_hx
#print axioms V3Gen.tendsto_weilQg_sc
#print axioms V3Gen.coer_vprime
#print axioms V3Gen.pos_vprime
#print axioms WeilOdd.L05_mixed
#print axioms HalfPlaneGRH.zeroFreeRightOf_half_iff
#print axioms LandauWindow.re_le_of_windows
#print axioms WindowGRH.rhAndGRH_of_windowBound
#print axioms WindowGRH.riemannHypothesis_of_zetaWindowBound
#print axioms BallWindow.kappa_eq
#print axioms BallWindow.kappa_eq_digamma
#print axioms BallWindow.archH_add_cosh_le
#print axioms BallWindow.kerHψ_sub_ramp
#print axioms BallWindow.abs_kerHψ_sub_ramp_le
#print axioms BallWindow.abs_kerH_sub_ramp_le
#print axioms BallWindow.norm_kerH_le_of_rh
#print axioms BallWindow.abs_zetaRamp_le_of_rh
#print axioms WindowGRH.rh_iff_zetaWindowBound
#print axioms WindowGRH.riemannHypothesis_of_zetaWindowLowerBound
#print axioms WindowGRH.rh_iff_zetaWindowLowerBound
#print axioms ZetaBalance.Setting.balance_const
#print axioms ZetaBalance.Setting.gram_primePart
#print axioms ZetaBalance.Setting.ASK_const
#print axioms ZetaBalance.Setting.balance
#print axioms ZetaBalance.BalanceData.zeta_le
#print axioms ZetaBalance.riemannHypothesis_of_zetaBalanceBound
#print axioms ZetaBalance.BalanceData.cyclicG_le
#print axioms ZetaBalance.rhAndGRH_of_balanceBound
#print axioms SlopeFrame.frame_inequality
#print axioms GramVolume.vol_comp_le
#print axioms EuclidLattice.bost
#print axioms EuclidLattice.supClosed
#print axioms EuclidLattice.frame
#print axioms GramVolume.volLe_iSup
#print axioms PlaceLattice.bost
#print axioms PlaceLattice.frame
#print axioms HermitianLattice.balanced
#print axioms HermitianLattice.frame
#print axioms FrameAtPlace.FrameCond.codim_le
#print axioms FrameAtPlace.FrameCond.codim_le_padded
#print axioms FrameAtPlace.FrameCond.restrictScalars
#print axioms PlaceLattice.spread_of_frameCond
#print axioms HermitianLattice.spread_of_frameCond
#print axioms KLattice.inner_ψ
#print axioms KLattice.isHermitian_map
#print axioms KLattice.hom_ψ
#print axioms KLattice.spread_of_frameCond
#print axioms KLattice.slope_withLattice
#print axioms KLattice.rk_top
#print axioms KLattice.deg_scale
#print axioms SlopeFrame.Frame.Spread.loss_le_rescale
#print axioms SlopeFrame.SlopeLattice.muMax_rescale
#print axioms SlopeFrame.Frame.loss_le_rescale_iff
#print axioms SlopeFrame.Frame.slope_rescale
#print axioms SlopeFrame.SlopeLattice.muMin_le_slope_le_muMax
#print axioms SlopeFrame.SlopeLattice.slopeGe_iff_le_muMin
#print axioms HermitianLattice.dual_anti
#print axioms HermitianLattice.saturation_top
#print axioms HermClasses.instMulActionDeco
#print axioms HermClasses.Lsh_of_isEmpty
#print axioms HermClasses.dia_smul
#print axioms HermClasses.mass_mk
#print axioms HermClasses.act_ext_eLast
#print axioms WeylFock.hw_mem_nabla
#print axioms WeylFock.DeltaOL_subset_DeltaN_std
#print axioms ZetaBalance.Setting.f_eq
#print axioms ZetaBalance.Setting.card_gal
#print axioms ZetaBalance.Setting.τ_eq
#print axioms HermForms.conj_pet
#print axioms HermForms.dOp_mem
#print axioms HermForms.gram_isHermitian
#print axioms HermForms.source_G
#print axioms HermForms.petAt_eq_map
#print axioms ZetaBalance.Setting.lpF_nonneg_le
#print axioms ZetaBalance.Setting.Ranks.FTypeG_nonpos
#print axioms ZetaBalance.Setting.Ranks.FInert_nonneg
#print axioms PeriodTarget.coeff_coefLast
#print axioms PeriodTarget.per_eq_classSum
#print axioms PeriodTarget.mem_Ctgt
#print axioms PeriodTarget.Nsrc_le
#print axioms ThetaChain.opU_zero
#print axioms ThetaChain.Chain.comp_zero
#print axioms ThetaChain.Chain.lift_add
#print axioms ThetaChain.detShift_wt_succ
#print axioms ThetaChain.Top.col_of_isEmpty
#print axioms ThetaChain.instMulActionDecoF
#print axioms ZetaBalance.rhAndGRH_of_sharpBound
#print axioms ZetaBalance.SharpData.nonempty_sixTermData
#print axioms ZetaBalance.KFrame.frame_le_of_frameCond
#print axioms ZetaBalance.rhAndGRH_of_sharpBoundPinned
#print axioms ZetaBalance.sixTermBound_of_inputs
#print axioms ZetaBalance.rhAndGRH_of_inputs
#print axioms HermClasses.finite_DCl
#print axioms HermClasses.finite_stab
#print axioms WeylFock.bidet_mem_nabla
#print axioms WeylFock.span_bidet
#print axioms ZetaBalance.finiteClasses_proved
#print axioms HermForms.formsLattice
#print axioms ZetaBalance.formsLattice_proved
#print axioms KLattice.slope_withLattice_eq
#print axioms KLattice.slope_rescale_withLattice_eq
#print axioms ZetaBalance.SharpObj.slopeFV_of_slopeM
#print axioms HermForms.isLattice_span_Mω
#print axioms ZetaBalance.SharpObj.isLattice_map_M
#print axioms HermForms.muArch_source_ge
#print axioms ZetaBalance.SharpObj.slopeFV_exact
#print axioms ZetaBalance.sharpParams
#print axioms ZetaBalance.Setting.Ranks.wt0_antitone
#print axioms ZetaBalance.SharpDesign.Adm.sum_natW_le
#print axioms ZetaBalance.SharpDesign.Adm.sum_wt0_le
#print axioms ZetaBalance.SharpDesign.Adm.log_k_le
#print axioms ZetaBalance.SharpDesign.Adm.card_E_le
#print axioms ZetaBalance.SharpDesign.Adm.lam_bounds
#print axioms ZetaBalance.SharpDesign.Adm.lam_add_log_two_le
#print axioms ZetaBalance.SharpDesign.Adm.logM_cube_le
#print axioms ZetaBalance.SharpDesign.Adm.log_g_mem
#print axioms ZetaBalance.exists_prime_norm_window
#print axioms ZetaBalance.SharpDesign.exists_prime_arithT
#print axioms ZetaBalance.sharpPrimes
#print axioms ZetaBalance.sharpSlopeFV
#print axioms ZetaBalance.frameLoss_of_sharpNI
#print axioms ZetaBalance.sharpBoundTheta_of_pinned
#print axioms ThetaChain.Data.comp_zero_inp
#print axioms ThetaNorm.th0_zero
#print axioms ThetaNorm.F0_zero
#print axioms ThetaNorm.sgStar_zero
#print axioms ThetaVol.volN_pos
#print axioms ThetaVol.XiFull.scale
#print axioms RowSpace.idemOf_empty
#print axioms RowSpace.map_Amb_eq_range
#print axioms RowSpace.tyPt_mul
#print axioms RowSpace.tyRep_apply
#print axioms InertModel.finite_edges
#print axioms InertModel.hecke_comm
#print axioms InertModel.exists_basis_edge
#print axioms InertModel.smul_mem_DeltaT_of_edge
#print axioms InertModel.smul_mem_NablaT_of_edge
#print axioms InertModel.hecke_mem_forms_DeltaT
#print axioms InertModel.hecke_mem_forms_NablaT
#print axioms InertModel.forms_free_DeltaT
#print axioms InertModel.forms_free_NablaT
#print axioms SelectionLemma.length_le
#print axioms SelectionLemma.selection
#print axioms KLattice.slopeArch_pseudo
#print axioms KLattice.slopeArch_ge_of_span
#print axioms KLattice.slopeArch_dual
#print axioms KLattice.slopeArch_le_of_dual_span
#print axioms PeriodTarget.antitone_of_interlace_right
#print axioms PeriodTarget.brConst_ne_zero
#print axioms PeriodTarget.exists_isFockProj
#print axioms ZetaBalance.Setting.Ranks.interlace
#print axioms ZetaBalance.SharpDesign.PinnedTo.interlace
#print axioms KLattice.exists_ker_sublattice
#print axioms ZetaBalance.KFrame.one_word_le
#print axioms ZetaBalance.KFrame.frame_le_of_one_word
#print axioms ChainCanon.discr_cmLat
#print axioms ChainCanon.tC_spec
#print axioms ChainCanon.sC_pos
#print axioms ChainCanon.mem_ideA
#print axioms ChainCanon.isTheta0_canonPin_iff
#print axioms ChainCanon.slice_slot0
#print axioms LocalLattice.nab_subset_edgeLat
#print axioms LocalLattice.bdual_nab_le_edgeDual
#print axioms LocalLattice.nab_subset_srcLat
#print axioms LocalLattice.bdual_nab_le_tgtLat
#print axioms LocalLattice.edgeLat_dualPair
#print axioms LocalLattice.bdual_edgeDual
#print axioms LocalLattice.exists_adapted_basis
#print axioms LocalLattice.exists_basis_NablaT
#print axioms LocalLattice.bdual_NablaT
#print axioms LocalLattice.bdual_nablaB_dualLat
#print axioms LocalLattice.bdual_NablaT_compare
#print axioms LocalLattice.pairE_mem_of_small
#print axioms LocalLattice.llpAt_of_llpAt
#print axioms LocalLattice.kappa_eq
#print axioms LocalLattice.kappa_nonneg
#print axioms LocalLattice.kappa_le_one
#print axioms LocalLattice.kappa_le
#print axioms LocalLattice.llpAt_of_kappa_lt
#print axioms ChainLocal.ideleOf_apply
#print axioms ChainLocal.isLocAt_unique
#print axioms ChainLocal.eq_idAtE
#print axioms ChainLocal.psi0_add
#print axioms ChainLocal.locOk
#print axioms ChainLocal.levG_spec
#print axioms ChainLocal.levU_zero
#print axioms ChainLocal.levU_of_ne_zero
#print axioms ChainHeis.isReps_repsOf
#print axioms ChainHeis.zero_mem_repsOf
#print axioms ChainHeis.card_repsOf
#print axioms ChainHeis.xdPin_xdU
#print axioms ChainHeis.unif_spec
#print axioms ChainHeis.isIdeleFam_detComp
#print axioms ChainHeis.not_evenPos_comp_conj
#print axioms ChainHeis.evenPos_or_comp_conj
#print axioms ZetaBalance.muC_spec
#print axioms ZetaBalance.muC_of_le
#print axioms ZetaBalance.genB_spec
#print axioms ZetaBalance.gτC_pow
#print axioms ZetaBalance.psi0_mem
#print axioms ZetaBalance.sqrt_mem
#print axioms ZetaBalance.subset_chainField
#print axioms ThetaChain.Hecke.coe_restrict
#print axioms ZetaBalance.isLift_muK
#print axioms ZetaBalance.coe_gτK
#print axioms ThetaChain.Data.jetsRat_iff
#print axioms ThetaChain.Top.jetsRat_iff
#print axioms ZetaBalance.kOk_of
#print axioms CMFormalInert.expLT_eq
#print axioms CMFormalInert.pow_mul_coeff_expLT
#print axioms CMFormalInert.coeff_expLT_eq_zero
#print axioms CMFormalInert.norm_coeff_expLT_le
#print axioms CMFormalInert.norm_coeff_subst_expLT_le
#print axioms CMFormalInert.norm_factorial_mul_coeff_subst_expLT_le
#print axioms CMFormalInert.exists_ltCoord
#print axioms CMFormalInert.cm_inert_jets
#print axioms CMFormalInert.Simeq.refl
#print axioms CMFormalInert.Simeq.symm
#print axioms CMFormalInert.Simeq.trans
#print axioms CMFormalInert.Simeq.add
#print axioms CMFormalInert.Simeq.neg
#print axioms CMFormalInert.Simeq.subst
#print axioms CMFormalInert.simeq_iff_sub
#print axioms CMFormalInert.simeq_smul_ell
#print axioms CMFormalInert.dwork
#print axioms CMFormalInert.simeq_zero_of_dwork
#print axioms CMFormalInert.coeff_serAB_herm
#print axioms CMFormalInert.expand_serAB_add_smul
#print axioms CMFormalInert.expLT_subst_logLT
#print axioms CMThetaOne.th0L_zero
#print axioms CMThetaOne.hasDerivAt_zetaW
#print axioms CMThetaOne.hasDerivAt_sigmaW
#print axioms CMThetaOne.eqOn_deriv_derivWeierstrassP
#print axioms CMThetaOne.zetaW_half
#print axioms CMThetaOne.th0_taylor
#print axioms CMThetaOne.th0_jets_mem
#print axioms CMThetaOne.th0_jets_mem_closure
#print axioms CMThetaOne.th0_jets_mem_range
#print axioms CMThetaOne.th0_jets_isAlgebraic
#print axioms CMThetaOne.th0_jets_int
#print axioms CMThetaOne.canon_jets_isAlgebraic
#print axioms CMThetaOne.canon_jets_int
#print axioms CMThetaOne.canon_jets_mem_range
#print axioms WeylSandwich.Delta_subset_nablaInt
#print axioms WeylSandwich.pow_smul_mem_Delta
#print axioms WeylSandwich.sandwich
#print axioms WeylSandwich.DeltaT_subset_NablaT
#print axioms WeylSandwich.pow_smul_mem_DeltaT
#print axioms WeylSandwich.forms_DeltaT_subset
#print axioms WeylSandwich.pow_smul_mem_forms
#print axioms WeylSandwich.sandExp_le
#print axioms CMFormalInert.isIntK_expLT_subst
#print axioms CMFormalInert.isIntK_ltAdd
#print axioms CMFormalInert.logLT_subst_ltAdd
#print axioms CMFormalInert.isDivK_of_isIntK_exp
#print axioms CMFormalInert.simeq_zero_iff_dwork
#print axioms CMFormalInert.isIntK_of_pow_eq
#print axioms CMFormalInert.C_mul_X_mul_exp_neg_ph
#print axioms CMFormalInert.map_be
#print axioms CMFormalInert.constantCoeff_be
#print axioms LocalRank.llpAt_of_rankAll
#print axioms LocalRank.goodSys_of_primitive
#print axioms LocalRank.goodSys_transport
#print axioms LocalRank.goodSys_card_le
#print axioms LocalRank.ncard_outEdges
#print axioms LocalRank.nEdges_ge
#print axioms LocalRank.nEdges_one
#print axioms LocalRank.smith_split
#print axioms LocalRank.goodRank_eq_smith
#print axioms FockNorm.capelli
#print axioms FockNorm.kapN_formula
#print axioms FockNorm.sandExp_le'
#print axioms WeylCount.dimW_eq_prod
#print axioms WeylCount.dimW_dual
#print axioms WeylCount.dimW_mul_choose
#print axioms WeylCount.dimW_flatW
#print axioms WeylCount.sum_har
#print axioms WeylCount.sum_prod_har
#print axioms WeylCount.pow_le_card_codim
#print axioms WeylCount.card_hyperplanes
#print axioms PadicUnits.legendre_lower
#print axioms PadicUnits.legendre_upper
#print axioms PadicUnits.factorial_eq_unit
#print axioms PadicUnits.norm_fUnit
#print axioms PadicUnits.exists_binomial_approx
#print axioms PadicUnits.exists_diagonal_congr
#print axioms PadicUnits.gram_window
#print axioms EllipticAdd.sigmaW_add_mul_sub
#print axioms EllipticAdd.weierstrassP_eq_iff
#print axioms EllipticAdd.zetaW_add
#print axioms EllipticAdd.weierstrassP_add
#print axioms EllipticAdd.sigmaW_two_mul
#print axioms EllipticAdd.wpC_eq_lc
#print axioms EllipticAdd.wpC_eq_G
#print axioms EllipticAdd.hasSum_weierstrassP
#print axioms EllipticLegendre.legendre
#print axioms EllipticDivisor.EllPole.exists_poly
#print axioms EllipticDivisor.Gq_pow_eq_poly
#print axioms EllipticDivisor.Gq_eq_zero_iff
#print axioms EllipticDivisor.tendsto_mul_Gq
#print axioms EllipticDivisor.hasDerivAt_Gq_neg
#print axioms EllipticDivisor.hasDerivAt_Gq
#print axioms EllipticDivisor.logDeriv_Gq
#print axioms EllipticDivisor.legendre_ne_zero
#print axioms EllipticSigma.sgStar_taylor
#print axioms EllipticSigma.sigE_taylor
#print axioms CMThetaOne.zetaW_half'
#print axioms CMThetaOne.th0_taylor'
#print axioms CMThetaOne.th0_jets_mem'
#print axioms CMThetaOne.th0_jets_mem_closure'
#print axioms CMThetaOne.th0_jets_mem_range'
#print axioms CMThetaOne.th0_jets_isAlgebraic'
#print axioms CMThetaOne.th0_jets_int'
#print axioms CMThetaOne.canon_jets_isAlgebraic'
#print axioms CMThetaOne.canon_jets_int'
#print axioms CMThetaOne.canon_jets_mem_range'
#print axioms HermForms.rows_span
#print axioms HermForms.rows_fg
#print axioms HermForms.DeltaN_subset_nablaN
#print axioms HermForms.kapN_smul_mem_DeltaN
#print axioms HermForms.exists_int_smul_mem_nablaN
#print axioms HermForms.exists_coeff_twist_mem_nablaN
#print axioms LetterFock.planeOf
#print axioms LetterFock.frob_pow
#print axioms LetterFock.liftSub_mem_gInt
#print axioms LetterFock.theta0_mem_nabla
#print axioms LetterFock.theta0_injOn
#print axioms LetterFock.theta0_surj
#print axioms LetterFock.theta_shape
#print axioms LetterFock.rowOp_theta0
#print axioms LetterFock.nf_theta0
#print axioms LetterFock.theta0_mem_nablaInt_iff
#print axioms LetterFock.thetaB_mem_nab_iff
#print axioms LetterFock.thetaB_mem_edgeLat_iff
#print axioms LetterFock.bilin_eq_lfock
#print axioms LetterFock.lfock_monomial
#print axioms LetterFock.lfock_letE
#print axioms LetterFock.theta0_nondeg
#print axioms GlRep.E_pfac
#print axioms GlRep.E_pfac_pfac
#print axioms GlRep.kill_of_chain
#print axioms GlRep.xproj_of_hw
#print axioms GlRep.isHw_xproj
#print axioms GlRep.xproj_lowSp
#print axioms GlRep.cas_comm
#print axioms GlRep.cas_gen
#print axioms GlRep.casVal_lt
#print axioms GlRep.le_hwSum
#print axioms GlRep.hwSum_eq
#print axioms GlRep.hw_eq_zero_of_mem_lowSp
#print axioms GlRep.isoPart_indep
#print axioms GlRep.iSup_isoPart
#print axioms GlRep.typeProj_E
#print axioms GlRep.typeProj_comp
#print axioms GlRep.typeProj_comm
#print axioms GlRep.typeProj_comm_typeProj
#print axioms GlRep.xproj_eq_typeProj
#print axioms GlRep.invForm_zero
#print axioms GlRep.isoAvg_spec
#print axioms GlRep.hwProj_int
#print axioms GlRep.isoProj_int
#print axioms GlRep.typeProj_int
#print axioms GlRep.kostant_int
#print axioms TwistedDegree.twCol_int
#print axioms TwistedDegree.twCol_deg
#print axioms TwistedDegree.twCol_ord
#print axioms TwistedDegree.twCol_cong
#print axioms TwistedDegree.JoinCond.colCond
#print axioms TwistedDegree.colK_plane
#print axioms TwistedDegree.colK_plane_const
#print axioms CMFormalBiadd.addLaw_lattice
#print axioms CMFormalBiadd.weierODE_lattice
#print axioms CMFormalBiadd.addLaw_weierODE_map
#print axioms CMFormalBiadd.isInt_rhoLT
#print axioms CMFormalBiadd.parallelogram
#print axioms CMFormalBiadd.be_symm
#print axioms CMFormalBiadd.be_biadd
#print axioms CMFormalBiadd.be_biadd_cm
#print axioms CMFormalBiadd.isInt_translate
#print axioms CMFormalBiadd.th0_eq_exp_neg_ph_mul
#print axioms CMFormalBiadd.serAB_biadd
#print axioms CMFormalBiadd.isHerm_C_mul_serAB
#print axioms CMFormalBiadd.be_classification
#print axioms CMFormalBiadd.be_classification_cm
#print axioms AddSubgroup.logIdx_add
#print axioms AddSubgroup.logIdx_mono
#print axioms Submodule.logIdx_smul
#print axioms Submodule.relIndex_smul
#print axioms Submodule.relIndex_inf_iInf_le
#print axioms NumberField.log_abs_norm_map_div
#print axioms LocalOrbit.prevVDist_spec
#print axioms LocalOrbit.even_posOf_iff
#print axioms LocalOrbit.FrameSys.rows_mem
#print axioms LocalOrbit.FrameSys.rows_strictMono
#print axioms LocalOrbit.FrameSys.Proper.le_card_evBefore
#print axioms LocalOrbit.FrameSys.card_evBefore_ge_anchor
#print axioms LocalOrbit.FrameSys.Proper.anchor_mem_seg
#print axioms LocalOrbit.FrameSys.Proper.anchor_lt_f
#print axioms LocalOrbit.FrameSys.push_le_push_first
#print axioms LocalOrbit.FrameSys.Proper.push_add_lt_push_anchor
#print axioms LocalOrbit.FrameSys.Proper.late_eq
#print axioms LocalOrbit.FrameSys.Proper.seg_eq
#print axioms LocalOrbit.FrameSys.Proper.card_late
#print axioms LocalOrbit.FrameSys.Proper.exists_row_of_top
#print axioms LocalOrbit.FrameSys.Proper.lateAt_strictMono
#print axioms LocalOrbit.FrameSys.Proper.lateAt_mem_late
#print axioms LocalOrbit.FrameSys.Proper.seg_add_J
#print axioms LocalOrbit.FrameSys.Proper.late_add_J
#print axioms LocalOrbit.FrameSys.Proper.loose_add_J
#print axioms LocalOrbit.FrameSys.Proper.nL_add_J
#print axioms LocalOrbit.FrameSys.Proper.push_add_J
#print axioms LocalOrbit.FrameSys.Proper.sum_late
#print axioms LocalOrbit.FrameSys.Proper.sum_card_late
#print axioms LocalOrbit.FrameSys.Proper.lt_J_mul
#print axioms LocalOrbit.FrameSys.Proper.three_lt_J
#print axioms LocalOrbit.SegOK
#print axioms LocalOrbit.IsGoodSet
#print axioms SymbolData.valS_zero
#print axioms SymbolData.topS_zero
#print axioms SymbolData.sum_piDeg
#print axioms LocalOrbit.FrameSys.isOneSided_zero
#print axioms LocalOrbit.FrameSys.segPush_X
#print axioms LocalOrbit.FrameSys.half_B_le_thrStar
#print axioms LocalOrbit.FrameSys.symGen
#print axioms LocalOrbit.FrameSys.mStar
#print axioms LocalOrbit.FrameSys.cPrime
#print axioms ChainData.letES_X
#print axioms ChainData.letES_comm
#print axioms ChainData.isWH_derivation
#print axioms ChainData.letES_X_isWH
#print axioms ChainData.letES_X_isWH_row
#print axioms ChainData.letES_diag_X
#print axioms ChainData.letES_diag_of_isWH
#print axioms ChainData.letterRep
#print axioms ChainData.finiteDimensional_LHom
#print axioms ChainData.letterRep_stable
#print axioms ChainData.modelMap
#print axioms ChainData.IsY
#print axioms ChainData.HCond
#print axioms ChainData.Dm
#print axioms ChainData.Dl
#print axioms ChainData.κp
#print axioms ChainData.n₀
#print axioms LocalOrbit.FrameSys.Mem
#print axioms PathBasis.colK_isWH
#print axioms PathBasis.PieriPath.card_change
#print axioms PathBasis.PieriPath.pathPoly_isWH
#print axioms PathBasis.PieriPath.colH_step
#print axioms PathBasis.PieriPath.colCond
#print axioms PathBasis.pathPoly_eq_prod
#print axioms PathBasis.pathPoly_map
#print axioms PathBasis.isStdFilling_canFill
#print axioms PathBasis.card_stdFilling
#print axioms PathBasis.sum_dimW_paths
#print axioms PathBasis.card_pathIdx
#print axioms PathBasis.pathFam
#print axioms KLattice.slopeLe_of_coord
#print axioms ZetaBalance.quotGram_spec
#print axioms KLattice.norm_hom_le_of_coisometry
#print axioms ZetaBalance.frame_of_sharpNI
#print axioms ZetaBalance.SharpObj.frameExists_of
#print axioms ZetaBalance.SharpObj.GainCert.idx_ge
#print axioms ZetaBalance.SharpObj.gain_of_cert
#print axioms ZetaBalance.SharpObj.GainCert.colength_le
#print axioms ZetaBalance.SharpObj.GainCert.le_N
#print axioms ZetaBalance.SharpObj.GainCert.N_le
#print axioms ZetaBalance.SharpObj.idx_eq_logIdx
#print axioms ZetaBalance.SharpObj.N_eq_of_principal
#print axioms ZetaBalance.Setting.DesignAdm.lt_of_cls_ne_split
#print axioms ZetaBalance.orbitPos_mem_topPositions
#print axioms ZetaBalance.TilePar.IsGood.prevV_spec
#print axioms ZetaBalance.Setting.DesignAdm.two_mul_scL1_le
#print axioms ZetaBalance.pairSetting_twoAdic
#print axioms ZetaBalance.Setting.TwoAdic.sum_log_div_le
#print axioms ZetaBalance.Setting.DesignAdm.sum_log_div_smallOrder_le
#print axioms ZetaBalance.Setting.not_collides_of_signal
#print axioms ZetaBalance.basePoint_mul_pow
#print axioms ZetaBalance.mem_scWb
#print axioms ZetaBalance.SharpDesign.FamAt.aZ_mem_scWa
#print axioms ZetaBalance.TilePar.IsGood.winCard_le_K
#print axioms ZetaBalance.Setting.collides_iff_of_inert
#print axioms ZetaBalance.tilePar_ok
#print axioms ZetaBalance.TilePar.IsGood.winCard_le_N₁
#print axioms ZetaBalance.IsVType
#print axioms ZetaBalance.SharpDesign.badTops
#print axioms ZetaBalance.Setting.cand
#print axioms ZetaBalance.sharpRange_of_cert
#print axioms KLattice.slopeLe_rescale_of_le_smul
#print axioms ZetaBalance.SharpObj.rangeLe_of_cert
#print axioms ZetaBalance.SharpObj.sourceRangeLe_of_muMaxLe
#print axioms KLattice.exists_smul_sublattice
#print axioms ZetaBalance.sharpMuMax_of_coordCert
#print axioms ZetaBalance.SharpObj.muMaxLe_of_coordCert
#print axioms PathSpan.inv_empty_left
#print axioms PathSpan.inv_singleton_left
#print axioms PathSpan.sg_eq_sgn
#print axioms PathSpan.straighten
#print axioms PathSpan.garnir_step
#print axioms PathSpan.garnir_all
#print axioms PathSpan.card_monomials
#print axioms PathBasis.pathFam_basis
#print axioms PathBasis.pathFam_basis_apply
#print axioms KLattice.slopeLe_of_twPair
#print axioms HermForms.pair_mem_one
#print axioms HermForms.pow_smul_mem_DeltaN_of_le
#print axioms HermForms.petTw_mem_of_Mint
#print axioms HermForms.slopeLe_source
#print axioms ZetaBalance.sharpMuMax
#print axioms ZetaBalance.sharpRange_of_certSmall
#print axioms ZetaBalance.frameLoss_of_sharpNI_cert
#print axioms CMFormalGauss.gauss_structure
#print axioms CMFormalGauss.gaussClass_of_isClosed
#print axioms CMFormalGauss.gaussClass_unramC
#print axioms CMFormalGauss.be_classification_cm'
#print axioms CMFormalGauss.be_classification_cm_bdd
#print axioms CMEquiv.sgStar_omK0_mul
#print axioms CMEquiv.cm_equiv
#print axioms CMEquiv.be_simeq_serAB_cm
#print axioms CMEquiv.isHerm_be_cm
#print axioms CMEquiv.be_classification_cm_omega
#print axioms UnramFrobLift.unramFrob
#print axioms UnramFrobLift.isHerm_be_cm'
#print axioms UnramFrobLift.be_classification_cm_omega'
#print axioms EllipticDivPoly.eval_ΨSq_eq_zero
#print axioms TorsTransl.isInt_translate'
#print axioms CMTorsion.cm_equiv'
#print axioms CMTorsion.be_simeq_serAB_cm'
#print axioms CMTorsion.isHerm_be_cm_classical
#print axioms CMTorsion.be_classification_cm_classical
#print axioms MvTay.mtay_mul
#print axioms MvTay.mtay_congr
#print axioms MvTay.constantCoeff_mtay
#print axioms MvTay.lineR_mtay
#print axioms MvTay.mtay_unit
#print axioms ThetaHeis.Iop_Iop_eq_smul
#print axioms ThetaHeis.Iop_mem_Th
#print axioms ThetaHeis.comp_mem_Th
#print axioms ThetaHeis.Iop_comp
#print axioms ThetaHeis.Iop_eq_finsum
#print axioms ThetaCompare.eq_smul_F0c
#print axioms ThetaCompare.thMoved_mem_Th
#print axioms ThetaCompare.theta_compare
#print axioms HermGS.exists_gsBasis
#print axioms HermGS.orth4_spec
#print axioms HermGS.pow4_theta_edual
#print axioms FormalQuad.quad_transfer
#print axioms FormalQuad.ph_simeq_serAB_diag
#print axioms ThetaHClass.isIntK_expMv_of_small
#print axioms ThetaHClass.hClass_exp
#print axioms ThetaHClass.HClass.mul
#print axioms ThetaHClass.HClass.change
#print axioms ThetaGauss.norm_coeff_pow_four_le
#print axioms ThetaGauss.theta_gauss
#print axioms ThetaGauss.theta_gauss'
#print axioms FirstMeans.boxSum_mono
#print axioms FirstMeans.prod_sum_rho
#print axioms FirstMeans.ext_add
#print axioms FirstAssembly.goodSys_le
#print axioms FirstAssembly.goodSys_split
#print axioms FirstAssembly.key_ineq
#print axioms FirstAssembly.boxSum_kappaF_le
#print axioms FirstAssembly.llp_first
#print axioms FirstAssembly.first_local
#print axioms OffTop.goodSys_offTop
#print axioms OffTop.offTop
#print axioms OffTop.first_local'
#print axioms SourceKeys.locPoly_offPlane
#print axioms SourceKeys.ad_one_Tp
#print axioms SourceCore.ordGe_of_gInt
#print axioms SourceCore.keyprod_gInt
#print axioms SourceCore.keyPres_unscaled
#print axioms SourceCore.keyPresSpan_mul
#print axioms SourceCore.iterate
#print axioms SourceCore.realise_core
#print axioms SourceOneSided.GapZeroKeyed
#print axioms SourceOneSided.DetDiv
#print axioms SourceOneSided.budgetDet
#print axioms SourceOneSided.label_keyPres
#print axioms SourceOneSided.otherDeg_le
#print axioms ZetaBalance.SharpDesign.Eexp_rat_nonneg
#print axioms ZetaBalance.SharpDesign.Eexp_gi_sub_nonneg
#print axioms ZetaBalance.SharpDesign.errT_nonneg
#print axioms ZetaBalance.SharpDesign.Fexp_rat_nonneg
#print axioms ZetaBalance.SharpDesign.Fexp_gi_nonpos
#print axioms ZetaBalance.SharpDesign.Fexp_sqrtd_nonpos
#print axioms ZetaBalance.SharpDesign.sExp_gi
#print axioms ZetaBalance.SharpDesign.sExp_gbar
#print axioms ZetaBalance.SharpDesign.sExp_cut
#print axioms ZetaBalance.SharpDesign.sExp_sqrtd
#print axioms ZetaBalance.SharpDesign.sExp_rat_of_not_mem
#print axioms ZetaBalance.SharpDesign.arithT_sharpT
#print axioms ZetaBalance.SharpDesign.gainAlpha₀_ne_zero
#print axioms ZetaBalance.SharpDesign.gainBeta₀_ne_zero
#print axioms ZetaBalance.SharpDesign.abs_sum_round_le
#print axioms ZetaBalance.SharpDesign.lnorm_elt_of_adm
#print axioms ZetaBalance.SharpDesign.log_norm_gain
#print axioms ZetaBalance.SharpDesign.log_norm_gain_map
#print axioms ZetaBalance.SharpDesign.gain_le
#print axioms ZetaBalance.SharpDesign.orbit_ineq
#print axioms ZetaBalance.SharpDesign.orbit_ineq_tr
#print axioms ZetaBalance.SharpDesign.card_basePts_mul_le
#print axioms ZetaBalance.SharpDesign.gains_ge_ask
#print axioms ZetaBalance.SharpDesign.ask_eq_sum
#print axioms ZetaBalance.SharpDesign.askU_eq_askE
#print axioms ZetaBalance.SharpDesign.sum_wt_filter
#print axioms ZetaBalance.SharpDesign.gain_le_of_adm
#print axioms ZetaBalance.SharpDesign.fallback_le
#print axioms ZetaBalance.Setting.pos_twistTop
#print axioms ZetaBalance.SharpDesign.wt_orbit
#print axioms ZetaBalance.tilePar_r
#print axioms ZetaBalance.gainBig_eventually
#print axioms ZetaBalance.Setting.TwoAdic.le_of_odd
#print axioms ZetaBalance.SharpDesign.losses_le
#print axioms ZetaBalance.SharpDesign.errors_le
#print axioms ZetaBalance.SharpDesign.rounding_le
#print axioms ZetaBalance.SharpDesign.cG_le
#print axioms ZetaBalance.SharpDesign.log_sharpT_le_lam
#print axioms ZetaBalance.SharpDesign.sum_sExp_logN
#print axioms ZetaBalance.SharpDesign.sum_Fexp_eq_Fo
#print axioms ZetaBalance.SharpDesign.gain_numbers
#print axioms ZetaBalance.SharpDesign.gain_numbers_adm
#print axioms ZetaBalance.SharpDesign.fewBadTops_iff
#print axioms ZetaBalance.ProdWeights.ind_le_sum_powersetCard
#print axioms ZetaBalance.ProdWeights.pexp_marked_ge
#print axioms ZetaBalance.Setting.DesignAdm.exists_tops_G1
#print axioms ZetaBalance.shares_of_approx
#print axioms ZetaBalance.SharpDesign.BTNarrow
#print axioms ZetaBalance.SharpDesign.G2At
#print axioms ZetaBalance.exists_le_boxMean
#print axioms ZetaBalance.Setting.DesignAdm.exists_design
#print axioms TwistWeights.twistSub_eq_comp
#print axioms TwistWeights.twistExps_eq
#print axioms TwistWeights.le_valS_iff
#print axioms TwistWeights.topS_le_iff
#print axioms CapacitySpan.valS_pathPoly
#print axioms CapacitySpan.topS_pathPoly
#print axioms CapacitySpan.span_subset_capSet
#print axioms CapacitySpan.finrank_capSpan
#print axioms CapacitySpan.card_capOK
#print axioms CapacitySpan.mem_capSet_map_iff
#print axioms CapacitySpan.gcomp_top_linearIndependent
#print axioms CapacitySpan.repr_eq_zero_of_mem_capSet
#print axioms CapacitySpan.capSet_eq_span
#print axioms CapacitySpan.capSet_image_map
#print axioms FlatDimPf.flatDim_le
#print axioms FlatDimPf.flatDim
#print axioms FlatDimPf.first_local_flat
#print axioms FirstCloud.cloud_count
#print axioms FirstCloud.exists_retract_targets
#print axioms FirstCloud.exists_adj_tgt
#print axioms FirstCloud.goodSys_cloud
#print axioms FirstCloud.cloud_dims
#print axioms FirstCloud.cloudStep
#print axioms FirstCloud.first_local''
#print axioms HarmDecomp.Pairs.sum_piL
#print axioms HarmDecomp.piL_mem_intP
#print axioms HarmDecomp.fj_mem_intP
#print axioms TwoLetter.eq_zero_of_beta
#print axioms HarmSplitPf.harmSplit_of
#print axioms HarmSplitPf.harmSplit
#print axioms HarmSplitPf.first_local''
#print axioms WeylDimPf.stdProd_linearIndependent
#print axioms WeylDimPf.nabla_eq_span
#print axioms WeylDimPf.finrank_nabla
#print axioms WeylDimPf.weylDim
#print axioms HwSatPf.hwSat_blocks
#print axioms HwSatPf.hwSat
#print axioms HwSatPf.first_local_cloud
#print axioms JetMinor.det_add_rankOne
#print axioms JetMinor.hasseDir_minorProd_eq_zero
#print axioms JetMinor.hasseDir_minorProd_eq_zero_cols
#print axioms JetMinor.frameJet
#print axioms KernelCount.qBinom_add
#print axioms KernelCount.card_subspace_eq_qBinom
#print axioms KernelCount.edge_count
#print axioms KernelCount.hecke_adjoint
#print axioms LocalContract.LocalChain.chain
#print axioms LocalContract.LocalChain.vGe
#print axioms LocalContract.LocalChain.Iprod
#print axioms LocalContract.Bridge
#print axioms LocalContract.NormLaw
#print axioms HeckeTheta.sum_conv
#print axioms HeckeTheta.hecke_chain
#print axioms HeckeTheta.iterate_hecke
#print axioms ZetaBalance.riemannHypothesis_of_zetaLatticeBound
#print axioms ZetaBalance.rhAndGRH_of_latticeBound
#print axioms ZetaBalance.riemannHypothesis_of_zetaTwistBound
#print axioms ZetaTwist.exists_winPair_twists
#print axioms ZetaTwist.exists_winPair_twists_one
#print axioms TwistFamily.exists_good_fin
#print axioms ZetaBalance.riemannHypothesis_of_zetaPairBound
#print axioms ZetaBalance.rhAndGRH_of_pairBound
#print axioms ZetaBalance.rhAndGRH_of_sixTermBound
#print axioms LinnikGRH.dirichletRH_of_rhAndGRH
#print axioms HalfPlaneGRH.RHandGRH.posDef_psi
#print axioms HalfPlaneGRH.RHandGRH.orbitLattice
#print axioms HalfPlaneGRH.RHandGRH.shortest
#print axioms HalfPlaneGRH.RHandGRH.balance
#print axioms HalfPlaneGRH.RHandGRH.weil_bound
#print axioms HalfPlaneGRH.RHandGRH.zetaWindowBound
#print axioms HalfPlaneGRH.RHandGRH.zetaRamp_le
#print axioms HalfPlaneGRH.RHandGRH.ball
#print axioms HalfPlaneGRH.RHandGRH.LFunction_ne_zero
#print axioms HalfPlaneGRH.RHandGRH.riemannZeta_ne_zero
#print axioms HalfPlaneGRH.RHandGRH.weylBound
#print axioms HalfPlaneGRH.RHandGRH.zeta_bound
#print axioms HalfPlaneGRH.RHandGRH.short_primes
#print axioms HalfPlaneGRH.RHandGRH.psi_isBigO
#print axioms HalfPlaneGRH.RHandGRH.psiChi_isBigO
#print axioms HalfPlaneGRH.RHandGRH.psiAP_isBigO
#print axioms HalfPlaneGRH.RHandGRH.divisor_isBigO
#print axioms HalfPlaneGRH.RHandGRH.squarefree_isBigO
#print axioms HalfPlaneGRH.RHandGRH.corollaries

/- The Standard Model's gauge group: what arithmetic fixes, and what it leaves open (formalisations/sm-anchor.md). -/
#print axioms SMAnchor.totient_le_two_iff
#print axioms SMAnchor.units_card_le_two_iff
#print axioms SMAnchor.order_of_primitiveRoot
#print axioms SMAnchor.quadratic_roots_of_unity
#print axioms SMAnchor.lockRational_six_iff
#print axioms SMAnchor.lockRational_two
#print axioms SMAnchor.lockRational_quadratic
#print axioms SMAnchor.lock_kernel
#print axioms SMAnchor.lock_mem_kernel
#print axioms SMAnchor.lock_order
#print axioms SMAnchor.lock_order_mem
#print axioms SMAnchor.lock_quadratic_pairs
#print axioms SMAnchor.lcm_six_iff
#print axioms SMAnchor.sm_smallest
#print axioms SMAnchor.lockPhase_eq_one_iff
#print axioms SMAnchor.sm_lock_trivial
#print axioms SMAnchor.lock_part_iff
#print axioms SMAnchor.lock_free_charges
#print axioms SMAnchor.lock_whole_charges_iff
#print axioms SMAnchor.lock_monopole_iff
#print axioms SMAnchor.lock_of_six_own_partner
#print axioms SMAnchor.lock_own_partner_iff
#print axioms SMAnchor.eisenstein_two_norms_three_pow
#print axioms SMAnchor.eisenstein_norm_four_pow
#print axioms SMAnchor.eisenstein_prime_witnesses
#print axioms SMAnchor.three_sq_ne_seven_sq
#print axioms SMAnchor.rat_three_sq_ne_seven
#print axioms SMAnchor.eisenstein_su2_no_quaternion
#print axioms SMAnchor.gaussian_su2_quaternion
#print axioms SMAnchor.eisenstein_other_form_quaternion
#print axioms SMAnchor.two_sq_ne_three_sq
#print axioms SMAnchor.rat_two_sq_ne_three
#print axioms SMAnchor.eisenstein_su2_dicyclic
#print axioms SMAnchor.gaussian_su2_no_dicyclic
#print axioms SMAnchor.lock_order_norms
#print axioms SMAnchor.z6_wilson_not_selfdual
#print axioms SMAnchor.summable_const_eq_zero
#print axioms SMAnchor.summable_class_eq_zero
#print axioms SMAnchor.summable_pow_class_eq_zero
#print axioms SMAnchor.gauge_weight_support
#print axioms SMAnchor.gauge_weight_support_sharp
#print axioms SMAnchor.controlled_translation_covariant
#print axioms SMAnchor.single_link_update_central
#print axioms SMAnchor.central_of_conj_finite
#print axioms SMAnchor.gauge_weight_central
#print axioms SMAnchor.summable_discontinuous_dense
#print axioms SMAnchor.fc_scalar_fin_two
#print axioms SMAnchor.eisHalfA_mem
#print axioms SMAnchor.eisHalfB_mem
#print axioms SMAnchor.eisenstein_weak_fc_scalar
#print axioms SMAnchor.eisenstein_weak_fc_pm_one
#print axioms SMAnchor.eisenstein_weak_gauge_weight
#print axioms SMAnchor.scalar_of_commute_blocks
#print axioms SMAnchor.blkUp_mem
#print axioms SMAnchor.blkDown_mem
#print axioms SMAnchor.eisenstein_weak_adjoint_table
#print axioms SMAnchor.eisenstein_colour_adjoint_table
#print axioms SMAnchor.eisenstein_colour_fc_scalar
#print axioms SMAnchor.eisenstein_sm_fc_central
#print axioms SMAnchor.eisenstein_sm_gauge_weight
#print axioms SMAnchor.matter_average_support
#print axioms SMAnchor.table_weight_support
#print axioms SMAnchor.eisenstein_doublet_table
#print axioms SMAnchor.eisenstein_triplet_table
#print axioms SMAnchor.infinite_dist_of_compact
#print axioms SMAnchor.gauge_class_sum_diverges
#print axioms SMAnchor.summable_prod_links
#print axioms SMAnchor.exists_biinvariant_weight
#print axioms SMAnchor.exists_ruler_weight
#print axioms SMAnchor.summable_den_pow
#print axioms SMAnchor.exists_local_ruler_weight
#print axioms SMAnchor.finite_mod_centraliser
#print axioms SMAnchor.eisenstein_stabiliser_finite
#print axioms SMAnchor.eisenstein_site_field_finite
#print axioms SMAnchor.holonomy_sum_diverges
#print axioms SMAnchor.exists_invariant_lattice
#print axioms SMAnchor.exists_equivariant_lattice
#print axioms SMAnchor.fixed_of_dense_finite_orbit
#print axioms SMAnchor.eq_zero_of_trace_mul
#print axioms SMAnchor.scalar_of_commute_all
#print axioms SMAnchor.finite_mod_scalars_of_finite_traces
#print axioms SMAnchor.site_field_finite_of_span
#print axioms SMAnchor.exists_invariant_posDef
#print axioms SMAnchor.exists_equivariant_posDef
#print axioms SMAnchor.exists_real_ruler
#print axioms SMAnchor.ruler_invisible
#print axioms SMAnchor.ruler_invisible_iff
#print axioms SMAnchor.ruler_invisible_self_iff
#print axioms SMAnchor.ruler_invisible_quotient
#print axioms SMAnchor.gauge_ruler_invisible
#print axioms SMAnchor.finite_gauge_in_disguise
#print axioms SMAnchor.gauge_matter_ruler_invisible
#print axioms SMAnchor.exists_split_basis
#print axioms SMAnchor.split_of_preserves
#print axioms SMAnchor.stabiliser_split
#print axioms SMAnchor.unitary_ruler_stabiliser
#print axioms SMAnchor.indefinite_ruler_stabiliser
#print axioms SMAnchor.isotropic_subspace_iff
#print axioms SMAnchor.isotropic_plane_iff
#print axioms SMAnchor.isotropic_half_iff
#print axioms SMAnchor.not_summable_of_fixed_unipotent
#print axioms SMAnchor.unipotent_pair_indefinite
#print axioms SMAnchor.site_field_span_needed
#print axioms SMAnchor.sum_two_eisenstein_norms
#print axioms SMAnchor.exists_fin_two_scaled_unitary
#print axioms SMAnchor.signs_invisible_mod
#print axioms SMAnchor.signs_invisible_of_cast_eq_zero
#print axioms SMAnchor.neg_form_isometry_iff
#print axioms SMAnchor.hypercharge_unique
#print axioms SMAnchor.sm_anomaly_free
#print axioms SMAnchor.hypercharge_not_unique
#print axioms SMAnchor.hypercharge_unique_rat
#print axioms SMAnchor.grav_of_gauge_rat
#print axioms SMAnchor.gauge_not_grav_real
#print axioms SMAnchor.anomaly_planes
#print axioms SMAnchor.lock_hypercharge_free
#print axioms SMAnchor.smFamily_consistent
#print axioms SMAnchor.exotic_fourteen
#print axioms SMAnchor.weyl_ge_fourteen
#print axioms SMAnchor.weyl_ge_fifteen
#print axioms SMAnchor.lock_smallest_charges
#print axioms SMAnchor.lock_part_smaller_charges
#print axioms SMAnchor.wedge_anomaly_succ
#print axioms SMAnchor.wedge_anomaly
#print axioms SMAnchor.wedge_anomaly_compl
#print axioms SMAnchor.wedge_coefficient_compl
#print axioms SMAnchor.wedge_gravity
#print axioms SMAnchor.wedgeAnomaly_sum_cubes
#print axioms SMAnchor.antisymmetric_matter
#print axioms SMAnchor.antisymmetric_matter_attained
#print axioms SMAnchor.fewest_carriers
#print axioms SMAnchor.wedge_content
#print axioms SMAnchor.fraction_packets
#print axioms SMAnchor.fifteen_le_fraction_packets
#print axioms SMAnchor.fraction_packets_attained
#print axioms SMAnchor.fraction_packets_bound_needed
#print axioms SMAnchor.cutCharges_two_blocks
#print axioms SMAnchor.smallest_pieces
#print axioms SMAnchor.low_pieces
#print axioms SMAnchor.pieces_charge
#print axioms SMAnchor.pieces_charge_balanced
#print axioms SMAnchor.upward_arrows_never_balance
#print axioms SMAnchor.balanced_pieces
#print axioms SMAnchor.markov_factor_le
#print axioms SMAnchor.fewest_pieces_close
#print axioms SMAnchor.closed_pieces_threefold
#print axioms SMAnchor.family_closes_with_three
#print axioms SMAnchor.neutrino_family_closes_with_two
#print axioms SMAnchor.copies_from_closing
#print axioms SMAnchor.six_pieces_one_copy
#print axioms SMAnchor.light_count
#print axioms SMAnchor.light_is_slope
#print axioms SMAnchor.one_light_threefold
#print axioms SMAnchor.family_directions
#print axioms SMAnchor.family_shears_close
#print axioms SMAnchor.three_le_copies
#print axioms SMAnchor.trace_two_iff_shear
#print axioms SMAnchor.closed_triangle_threefold
#print axioms SMAnchor.up_quark_triangle
#print axioms SMAnchor.triangle_and_one_more_shear
#print axioms SMAnchor.triangle_against_the_arrows
#print axioms SMAnchor.triangle_fits_iff
#print axioms SMAnchor.plain_breaks_one_or_three
#print axioms SMAnchor.triangle_ranks
#print axioms SMAnchor.triangle_two_equal_pieces
#print axioms SMAnchor.triangle_unequal_pieces
#print axioms SMAnchor.family_finite_index_iff
#print axioms SMAnchor.triangle_shears_free_iff
#print axioms SMAnchor.finite_index_free_iff
#print axioms SMAnchor.up_quark_triangle_finite_index_free_iff
#print axioms SMAnchor.two_directions_iff
#print axioms SMAnchor.equation_breaks
#print axioms SMAnchor.breaks_count
#print axioms SMAnchor.four_equal_breaks_iff
#print axioms SMAnchor.family_from_equation_iff
#print axioms SMAnchor.one_turn_triangle
#print axioms SMAnchor.one_turn_at_most_three
#print axioms SMAnchor.three_copies_fill_one_turn
#print axioms SMAnchor.four_pieces_one_turn
#print axioms SMAnchor.shared_quarks_six_copies
#print axioms SMAnchor.four_copies_other_doublets
#print axioms SMAnchor.against_the_arrows_five_copies
#print axioms SMAnchor.two_turns_five_copies
#print axioms SMAnchor.alike_copies_trace
#print axioms SMAnchor.copies_divide_squares
#print axioms SMAnchor.alike_copies_close
#print axioms SMAnchor.family_closes_in_any_order
#print axioms SMAnchor.family_fits_iff
#print axioms SMAnchor.alike_copies_own_grid
#print axioms SMAnchor.alike_copies_left_over
#print axioms SMAnchor.alike_breaks_at_most_five
#print axioms SMAnchor.three_or_more_is_three
#print axioms SMAnchor.equal_breaks_iff
#print axioms SMAnchor.strengths_count_turns
#print axioms SMAnchor.strengths_in_every_grid
#print axioms SMAnchor.one_turn_iff_twelve
#print axioms SMAnchor.twelve_at_most_three
#print axioms SMAnchor.turns_need_pieces
#print axioms SMAnchor.alike_copies_limit
#print axioms SMAnchor.alike_copies_iff
#print axioms SMAnchor.alike_copies_least_strength
#print axioms SMAnchor.four_pieces_all_joined
#print axioms SMAnchor.four_ranks_threefold
#print axioms SMAnchor.one_more_piece_closes
#print axioms SMAnchor.three_ranks_threefold
#print axioms SMAnchor.smallest_on_every_piece
#print axioms SMAnchor.other_ranks_on_every_piece
#print axioms SMAnchor.ranks_fix_arrows
#print axioms SMAnchor.lists_below_ten_branes
#print axioms SMAnchor.fewest_matter_fields
#print axioms SMAnchor.light_needs_three_stacks
#print axioms SMAnchor.smallest_with_light_and_force
#print axioms SMAnchor.two_like_branes_are_enough
#print axioms SMAnchor.light_and_force_without_closing
#print axioms SMAnchor.families_leave_light
#print axioms SMAnchor.equal_copies_are_three
#print axioms SMAnchor.five_pieces_never_close
#print axioms SMAnchor.fewest_branes_with_light_and_force
#print axioms SMAnchor.any_number_of_families_leaves_light
#print axioms SMAnchor.three_families_close_with_light
#print axioms SMAnchor.one_fact_alone
#print axioms SMAnchor.empty_piece_and_two_like_branes
#print axioms SMAnchor.six_pieces_with_light_and_force
#print axioms SMAnchor.open_list_with_light_and_force
#print axioms SMAnchor.closing_common_divisor
#print axioms SMAnchor.full_lock
#print axioms SMAnchor.closing_locks_light
#print axioms SMAnchor.no_lock_without_the_condition
#print axioms SMAnchor.family_light_charges
#print axioms SMAnchor.light_charges_count_opposite_matter
#print axioms SMAnchor.family_forces_are_sm_group
#print axioms SMAnchor.family_matter_is_standard
#print axioms SMAnchor.disturbances_spare_the_group
#print axioms SMAnchor.bound_forces_are_strong_and_light
#print axioms SMAnchor.mirrored_pieces_close
#print axioms SMAnchor.mirrored_sets_twist
#print axioms SMAnchor.mirror_needs_three_pairs
#print axioms SMAnchor.mirrored_families_two_or_four
#print axioms SMAnchor.mirror_needs_six_places
#print axioms SMAnchor.mirrored_force_needs_ten_branes
#print axioms SMAnchor.five_branes_and_their_images
#print axioms SMAnchor.mirrored_two_and_four_families
#print axioms SMAnchor.mirrored_three_families_with_an_empty_piece
#print axioms SMAnchor.mirrored_two_families
#print axioms SMAnchor.mirrored_three_families_alone
#print axioms SMAnchor.mirrored_three_families
#print axioms SMAnchor.mirrored_any_number_of_families
#print axioms SMAnchor.mirrored_any_number_on_three_stacks
#print axioms SMAnchor.mirrored_four_places
#print axioms SMAnchor.balance_and_light_give_families
#print axioms SMAnchor.net_families_leave_light
#print axioms SMAnchor.closed_sets_twist
#print axioms SMAnchor.further_pieces_close_any_set
#print axioms SMAnchor.any_number_of_families_on_eight_pieces
#print axioms SMAnchor.seven_branes_or_nine
#print axioms SMAnchor.other_numbers_need_nine_branes
#print axioms SMAnchor.seven_branes_with_empty_pieces
#print axioms SMAnchor.nine_branes_are_enough
#print axioms SMAnchor.closing_needs_threefold_charge
#print axioms SMAnchor.families_are_the_threefold_charge
#print axioms SMAnchor.coprime_charges_prime_to_six
#print axioms SMAnchor.twist_blind_rules_set_no_limit
#print axioms SMAnchor.twist_blind_rules_allow_all_or_none
#print axioms SMAnchor.trivial_table_iff
#print axioms SMAnchor.same_braid_iff
#print axioms SMAnchor.piece_is_one_braid
#print axioms SMAnchor.closing_is_full_twists
#print axioms SMAnchor.closing_loops_wind_evenly
#print axioms SMAnchor.odd_families_give_three_loops
#print axioms SMAnchor.loops_of_few_families
#print axioms SMAnchor.matter_differs_iff
#print axioms SMAnchor.three_families_from_both_sides
#print axioms SMAnchor.stack_rule_gives_three
#print axioms SMAnchor.stack_rule_iff
#print axioms SMAnchor.three_families_give_a_curve_and_a_point
#print axioms SMAnchor.such_a_curve_can_be_elliptic
#print axioms SMAnchor.antimatter_has_the_same_curve
#print axioms SMAnchor.antimatter_is_the_opposite_point
#print axioms SMAnchor.curve_and_point_know_everything
#print axioms SMAnchor.matter_is_like_antimatter_iff
#print axioms SMAnchor.alike_iff_mixing_can_be_made_real
#print axioms SMAnchor.curve_knows_everything_iff
#print axioms SMAnchor.masses_on_four_stacks
#print axioms SMAnchor.neutrino_mass_on_four_stacks
#print axioms SMAnchor.higgs_fields_stay_apart
#print axioms SMAnchor.outside_effect_leaves_two_charges
#print axioms SMAnchor.doublets_left_over
#print axioms SMAnchor.own_image_even
#print axioms SMAnchor.never_three_without_empty_pieces
#print axioms SMAnchor.two_families_without_empty_pieces
#print axioms SMAnchor.equal_numbers_of_charge
#print axioms SMAnchor.families_leave_light_doublets
#print axioms SMAnchor.odd_families_leave_a_massless_quark
#print axioms SMAnchor.three_families_with_every_mass
#print axioms SMAnchor.two_families_with_every_mass
#print axioms SMAnchor.three_families_every_piece_filled
#print axioms SMAnchor.four_pieces_with_images
#print axioms SMAnchor.three_stacks_carry_families
#print axioms SMAnchor.three_stacks_and_one_empty_place
#print axioms SMAnchor.six_places_allow_one_and_two
#print axioms SMAnchor.three_stacks_with_more_places
#print axioms SMAnchor.hypercharge_alone_iff
#print axioms SMAnchor.fewest_branes_three_copies
#print axioms SMAnchor.one_light_iff_weak_stack
#print axioms SMAnchor.fewest_branes_three_families
#print axioms SMAnchor.fewest_branes_occur
#print axioms SMAnchor.copies_with_more_places
#print axioms SMAnchor.mirror_on_four_places
#print axioms SMAnchor.ten_branes_fill_all_places
#print axioms SMAnchor.filled_places_occur
#print axioms SMAnchor.four_breaks_one_equation
#print axioms SMAnchor.four_breaks_iff
#print axioms SMAnchor.real_equation_with_four_breaks
#print axioms SMAnchor.six_breaks_can_be_moved
#print axioms SMAnchor.ten_branes_on_an_equation
#print axioms SMAnchor.nothing_to_adjust_iff
#print axioms SMAnchor.nothing_to_adjust_gives_threes
#print axioms SMAnchor.nothing_to_adjust_iff_three_families
#print axioms SMAnchor.nothing_to_adjust_and_fewest_branes
#print axioms SMAnchor.two_turns_allow_four_families
#print axioms SMAnchor.shared_breaks_allow_one_and_two
#print axioms SMAnchor.one_turn_with_mirror_at_most_three
#print axioms SMAnchor.one_turn_with_mirror_occurs
#print axioms SMAnchor.one_turn_mirror_and_mixing_iff
#print axioms SMAnchor.five_families_without_a_demand
#print axioms SMAnchor.three_families_with_simple_charges
#print axioms SMAnchor.simple_charges_odd_families
#print axioms SMAnchor.two_turns_with_mirror_occurs
#print axioms SMAnchor.families_apart_from_image_iff
#print axioms SMAnchor.fewest_places_apart_from_image
#print axioms SMAnchor.families_limited_by_turns
#print axioms SMAnchor.strong_stacks_carry_families
#print axioms SMAnchor.strong_stacks_limited_by_turns
#print axioms SMAnchor.three_strong_stacks_on_one_turn
#print axioms SMAnchor.families_on_several_strong_stacks_iff
#print axioms SMAnchor.four_families_with_leptons_as_a_fourth_colour
#print axioms SMAnchor.quark_masses_keep_the_strong_stack
#print axioms SMAnchor.stacks_without_mirror_carry_families
#print axioms SMAnchor.stacks_filling_a_point
#print axioms SMAnchor.further_colour_filling_a_point
#print axioms SMAnchor.families_and_colours_filling_a_point_iff
#print axioms SMAnchor.eight_families_with_a_further_colour
#print axioms SMAnchor.four_families_at_one_point_without_mirror
#print axioms SMAnchor.strong_stacks_filling_a_point_with_mirror
#print axioms SMAnchor.fourth_colour_filling_a_point_with_mirror
#print axioms SMAnchor.point_fits_on_one_turn
#print axioms SMAnchor.strong_stacks_at_one_point
#print axioms SMAnchor.one_strong_stack_at_one_point
#print axioms SMAnchor.families_at_one_point_with_mirror_iff
#print axioms SMAnchor.families_filling_a_point_with_mirror_iff
#print axioms SMAnchor.families_on_one_strong_stack_at_one_point_iff
#print axioms SMAnchor.arrows_into_weak_stack_at_one_point
#print axioms SMAnchor.families_staying_together_at_one_point
#print axioms SMAnchor.families_staying_together_with_mirror_iff
#print axioms SMAnchor.families_filling_a_point_and_staying_together_iff
#print axioms SMAnchor.four_families_staying_together_with_mirror
#print axioms SMAnchor.filled_without_mirror_staying_together_iff
#print axioms SMAnchor.more_families_staying_together_without_mirror
#print axioms SMAnchor.bound_stacks_carry_all_families
#print axioms SMAnchor.three_stacks_are_bound_stacks
#print axioms SMAnchor.families_on_bound_stacks_iff
#print axioms SMAnchor.three_places_at_least
#print axioms SMAnchor.three_places_with_mirror
#print axioms SMAnchor.branes_on_three_places_iff
#print axioms SMAnchor.fewest_branes_with_lasting_matter_iff
#print axioms SMAnchor.three_families_on_three_places
#print axioms SMAnchor.three_places_alike
#print axioms SMAnchor.fewest_branes_without_mirror_iff
#print axioms SMAnchor.three_families_without_mirror
#print axioms SMAnchor.heaviest_mass_is_the_sum
#print axioms SMAnchor.fewest_branes_on_three_places_iff
#print axioms SMAnchor.equal_numbers_on_three_places_iff
#print axioms SMAnchor.matter_lasts_iff
#print axioms SMAnchor.six_branes_with_lasting_matter_iff
#print axioms SMAnchor.seven_branes_with_light
#print axioms SMAnchor.families_with_light_pass
#print axioms SMAnchor.one_family_is_the_smallest_iff
#print axioms SMAnchor.one_family_has_the_fewest_carriers_iff
#print axioms SMAnchor.strings_of_families_with_light
#print axioms SMAnchor.fourteen_fields_on_eight_branes
#print axioms SMAnchor.light_alone_keeps_matter_massless
#print axioms SMAnchor.families_with_light_are_locked
#print axioms SMAnchor.lasting_matter_needs_fourteen_fields
#print axioms SMAnchor.one_family_is_the_smallest_matter_iff
#print axioms SMAnchor.smallest_closing_set
#print axioms SMAnchor.both_doublet_numbers_close
#print axioms SMAnchor.smallest_closing_set_iff
#print axioms SMAnchor.strings_are_matter_fields
#print axioms SMAnchor.smallest_closing_set_with_light
#print axioms SMAnchor.families_with_light_close
#print axioms SMAnchor.smallest_closing_set_with_light_iff
#print axioms SMAnchor.smallest_closing_set_with_every_place_filled_iff
#print axioms SMAnchor.families_close_with_empty_places
#print axioms SMAnchor.smallest_closing_set_with_free_places_iff
#print axioms SMAnchor.higgs_stack_has_two_branes
#print axioms SMAnchor.colours_differ_iff
#print axioms SMAnchor.copies_have_the_features
#print axioms SMAnchor.families_are_the_smallest_matter_iff
#print axioms SMAnchor.three_families_are_the_smallest_matter_iff
#print axioms SMAnchor.whole_families_are_the_smallest_iff
#print axioms SMAnchor.matter_with_neutrino_masses_iff
#print axioms SMAnchor.one_neutrino_has_no_mass
#print axioms SMAnchor.each_feature_is_needed
#print axioms SMAnchor.smallest_matter_with_dark_matter_iff
#print axioms SMAnchor.one_neutrino_has_no_mass_beside_dark_matter
#print axioms SMAnchor.least_numbers_of_a_world
#print axioms SMAnchor.smallest_world_iff
#print axioms SMAnchor.hot_universe_count_iff
#print axioms SMAnchor.from_six_dimensions_only_mirror_matter
#print axioms SMAnchor.dimensions_where_charges_cancel
#print axioms SMAnchor.families_fit_only_four_dimensions
#print axioms SMAnchor.hypercharge_alone_wants_four_dimensions
#print axioms SMAnchor.sizes_of_charge_in_many_dimensions
#print axioms SMAnchor.smallest_light_iff
#print axioms SMAnchor.each_field_has_its_multiple
#print axioms SMAnchor.lock_of_the_smallest_light
#print axioms SMAnchor.only_light_lengths
#print axioms SMAnchor.longest_light_iff
#print axioms SMAnchor.sixth_multiple_iff
#print axioms SMAnchor.charges_end_at_six
#print axioms SMAnchor.smallest_light_on_smaller_grids
#print axioms SMAnchor.tightest_lock_iff
#print axioms SMAnchor.largest_lock_for_each_number
#print axioms SMAnchor.square_rule
#print axioms SMAnchor.two_squares_rule
#print axioms SMAnchor.volume_and_lock
#print axioms SMAnchor.smallest_volume_iff
#print axioms SMAnchor.smallest_volume_for_each_number
#print axioms SMAnchor.pair_copies_of_one
#print axioms SMAnchor.hidden_lights_need_three
#print axioms SMAnchor.mixed_branes_need_three
#print axioms SMAnchor.pair_copies_on_any_space
#print axioms SMAnchor.half_bending_needs_three
#print axioms SMAnchor.families_from_a_field
#print axioms SMAnchor.balance_leaves_no_anomaly
#print axioms SMAnchor.no_mirror_needs_three
#print axioms SMAnchor.three_families_pattern
#print axioms SMAnchor.coupling_needs_two_labels
#print axioms SMAnchor.zero_diagonal_masses
#print axioms SMAnchor.even_along_three_pairs
#print axioms SMAnchor.multiple_of_four_families
#print axioms SMAnchor.balanced_field_unstable
#print axioms SMAnchor.twisted_box_holds_families
#print axioms SMAnchor.anomalies_leave_whole_families
#print axioms SMAnchor.like_arrows_le
#print axioms SMAnchor.orbifold_families
#print axioms SMAnchor.yukawa_charges
#print axioms SMAnchor.family_anomalies
#print axioms SMAnchor.family_anomaly_free_iff
#print axioms SMAnchor.family_number_free
#print axioms SMAnchor.families_eq_colours
#print axioms SMAnchor.triality_families
#print axioms SMAnchor.z16_families
#print axioms SMAnchor.wang_families
#print axioms SMAnchor.anomaly_families
#print axioms SMAnchor.trace_anomaly_ray
#print axioms SMAnchor.trace_anomaly_relation
#print axioms SMAnchor.trace_anomaly_weight
#print axioms SMAnchor.trace_anomaly_colours
#print axioms SMAnchor.trace_anomaly_families
#print axioms SMAnchor.trace_anomaly_singlets
#print axioms SMAnchor.trace_anomaly_vectors
#print axioms SMAnchor.trace_anomaly_one_colour
#print axioms SMAnchor.trace_anomaly_spinor
#print axioms SMAnchor.trace_anomaly_spinor_two
#print axioms SMAnchor.trace_anomaly_three_blocks
#print axioms SMAnchor.trace_anomaly_spinor_lock
#print axioms SMAnchor.spinor_family_anomaly
#print axioms SMAnchor.spinor_family_conjugate
#print axioms SMAnchor.spinor_family_centre
#print axioms SMAnchor.trace_anomaly_spinor_chiral
#print axioms SMAnchor.trace_anomaly_spinor_replicated
#print axioms SMAnchor.trace_anomaly_spinor_all
#print axioms SMAnchor.trace_anomaly_spinor_fields
#print axioms SMAnchor.trace_anomaly_spinor_wang
#print axioms SMAnchor.trace_anomaly_spinor_cyclic
#print axioms SMAnchor.trace_anomaly_spinor_five
#print axioms SMAnchor.fibre_twin
#print axioms SMAnchor.fibre_three_families
#print axioms SMAnchor.fibre_d3_families
#print axioms SMAnchor.fibre_forced_families
#print axioms SMAnchor.data_zero_set
#print axioms SMAnchor.described_countable
#print axioms SMAnchor.described_null
#print axioms SMAnchor.window_undecided
#print axioms SMAnchor.rules_predict_few
#print axioms SMAnchor.exists_short_texts
#print axioms SMAnchor.short_rules_predict_few
#print axioms SMAnchor.exists_exact_finite_average
#print axioms SMAnchor.exists_exact_link_average
#print axioms SMAnchor.exists_exact_weighted_average
#print axioms SMAnchor.circle_denseRange_zpow_of_trace
#print axioms SMAnchor.eisenstein_su2_dense
#print axioms SMAnchor.eisenstein_su3_dense
#print axioms SMAnchor.smOfFactors_surjective
#print axioms SMAnchor.smGroup_compact_connected
#print axioms SMAnchor.eisenstein_sm_dense
#print axioms SMAnchor.eisenstein_sm_gauge_weight_thirteen
#print axioms SMAnchor.sm_averages_whole_numbers
#print axioms SMAnchor.exists_finite_total_of_finite_stabilisers
#print axioms SMAnchor.finite_total_iff_finite_stabilisers
#print axioms SMAnchor.finite_total_links_iff
#print axioms SMAnchor.exists_finite_joint_centraliser
#print axioms SMAnchor.exists_exact_biinvariant_weight
#print axioms SMAnchor.exact_weight_links
#print axioms SMAnchor.fixed_law_sum_mean_le
#print axioms SMAnchor.exists_exact_integrals_on_open
#print axioms SMAnchor.familyTrace_diagonal
#print axioms SMAnchor.familyTrace_sub_inv
#print axioms SMAnchor.family_symmetric_iff
#print axioms SMAnchor.family_chirality
#print axioms SMAnchor.light_beside_iff
#print axioms SMAnchor.lightBeside_iff
#print axioms SMAnchor.lightBeside_five
#print axioms SMAnchor.light_is_unique
#print axioms SMAnchor.copies_equal
#print axioms SMAnchor.cubic_total
#print axioms SMAnchor.families_complete
#print axioms SMAnchor.netFamilies_pairs
#print axioms SMAnchor.mirrorPairs_iff
#print axioms SMAnchor.light_with_heavy_matter_iff
#print axioms SMAnchor.lightAlone_iff
#print axioms SMAnchor.three_plus_two_iff
#print axioms SMAnchor.two_colours_too
#print axioms SMAnchor.once_each_gives_three
#print axioms SMAnchor.once_each_eleven
#print axioms SMAnchor.hidden_three_two_iff
#print axioms SMAnchor.hidden_directions_iff
#print axioms SMAnchor.hidden_two_unlike
#print axioms SMAnchor.twisted_dim_dvd
#print axioms SMAnchor.twisted_copies_dvd
#print axioms SMAnchor.twisted_descent_iff
#print axioms SMAnchor.twisted_weights_fixed
#print axioms SMAnchor.no_chirality_over_two_fields
#print axioms SMAnchor.light_ray_of_odd_copies
#print axioms SMAnchor.one_copy_iff_light_ray
#print axioms SMAnchor.light_cone_pair
#print axioms SMAnchor.wedgePair_conj
#print axioms SMAnchor.wedgePair_decomposable
#print axioms SMAnchor.coupling_two_tens_five
#print axioms SMAnchor.coupling_two_tens_iff
#print axioms SMAnchor.coupling_three_vectors_three
#print axioms SMAnchor.coupling_three_vectors_iff
#print axioms SMAnchor.antisymm_reach_iff
#print axioms SMAnchor.tensor_reach_iff
#print axioms SMAnchor.half_spinor_one_family
#print axioms SMAnchor.eisenstein_even_not_unimodular
#print axioms SMAnchor.quat_two_three_anisotropic
#print axioms SMAnchor.sm_complete_families
#print axioms SMAnchor.short_charges
#print axioms SMAnchor.balanced_three
#print axioms SMAnchor.balanced_four
#print axioms SMAnchor.short_charges_balanced
#print axioms SMAnchor.short_charges_two_halves
#print axioms SMAnchor.force_grid_cell
#print axioms SMAnchor.force_grid_cell_corners
#print axioms SMAnchor.forces_left_at_corner
#print axioms SMAnchor.farthest_from_force_grid
#print axioms SMAnchor.chessboard_sums_vanish
#print axioms SMAnchor.chessboard_balances_iff
#print axioms SMAnchor.chessboard_corners_one_family
#print axioms SMAnchor.twelve_directions_overlap
#print axioms SMAnchor.three_way_heavy_direction
#print axioms SMAnchor.three_way_every_direction
#print axioms SMAnchor.three_way_mixing
#print axioms SMAnchor.three_way_mixing_gap
#print axioms SMAnchor.noShuffle_diagonal
#print axioms SMAnchor.noShuffle_mem
#print axioms SMAnchor.shear_mem_of_signs
#print axioms SMAnchor.shear_ker_of_signs
#print axioms SMAnchor.mem_signFlip
#print axioms SMAnchor.mem_or_flip_of_shears
#print axioms SMAnchor.hom_eq_of_shears
#print axioms SMAnchor.hom_image_two
#print axioms SMAnchor.hom_image_two_of_facts
#print axioms SMAnchor.hom_perm_three_image_two
#print axioms SMAnchor.hom_perm_three_sq
#print axioms SMAnchor.hom_comm_image_two
#print axioms SMAnchor.hom_comm_sq
#print axioms SMAnchor.higgs_home
#print axioms SMAnchor.higgs_home_charges
#print axioms SMAnchor.higgs_home_conditions
#print axioms SMAnchor.higgs_hexagon
#print axioms SMAnchor.higgs_home_unique
#print axioms SMAnchor.higgs_home_six
#print axioms SMAnchor.mirrors_keep_iff
#print axioms SMAnchor.mirrors_flip_iff
#print axioms SMAnchor.higgs_home_fields
#print axioms SMAnchor.tilt_alone_keeps_directions
#print axioms SMAnchor.tilt_into_mirror
#print axioms SMAnchor.tilt_keeps_iff
#print axioms SMAnchor.tilt_keeps_charge
#print axioms SMAnchor.tilt_keeps_fields
#print axioms SMAnchor.tilt_ends
#print axioms SMAnchor.higgs_home_full_tilt
#print axioms SMAnchor.hill_base_height
#print axioms SMAnchor.hill_dome
#print axioms SMAnchor.hill_top
#print axioms SMAnchor.hill_top_iff
#print axioms SMAnchor.hill_height_only
#print axioms SMAnchor.hill_mirror
#print axioms SMAnchor.hill_cos
#print axioms SMAnchor.hill_free_lean
#print axioms SMAnchor.hill_first_touch
#print axioms SMAnchor.hill_summit
#print axioms SMAnchor.hill_summit_cube
#print axioms SMAnchor.hill_standard_model
#print axioms SMAnchor.hill_standard_model_cell
#print axioms SMAnchor.hill_fourth_step
#print axioms SMAnchor.hill_fourth_step_top
#print axioms SMAnchor.hill_fourth_step_floor
#print axioms SMAnchor.hill_fourth_step_free
#print axioms SMAnchor.hill_fourth_step_landing
#print axioms SMAnchor.hill_fourth_step_hypercharge
#print axioms SMAnchor.hill_fourth_step_six
#print axioms SMAnchor.spacetime_ruler_mirrors
#print axioms SMAnchor.spacetime_ruler_forced
#print axioms SMAnchor.spacetime_ruler_overlaps
#print axioms SMAnchor.spacetime_ruler_gap_free
#print axioms SMAnchor.spacetime_frame
#print axioms SMAnchor.spacetime_frame_ruler
#print axioms SMAnchor.spacetime_basic_mirrors
#print axioms SMAnchor.spacetime_mirror
#print axioms SMAnchor.spacetime_corners
#print axioms SMAnchor.spacetime_corner_mirrors
#print axioms SMAnchor.spacetime_corner_six
#print axioms SMAnchor.spacetime_cell
#print axioms SMAnchor.spacetime_cell_symmetry
#print axioms SMAnchor.spacetime_cell_family
#print axioms SMAnchor.spacetime_cell_balanced
#print axioms SMAnchor.spacetime_cell_two_orientations
#print axioms SMAnchor.split_ruler_symm
#print axioms SMAnchor.split_ruler_inside
#print axioms SMAnchor.split_ruler_five
#print axioms SMAnchor.split_gap_free_iff
#print axioms SMAnchor.split_gap_free_arith
#print axioms SMAnchor.split_gap_free_two_three
#print axioms SMAnchor.split_gap_free_one
#print axioms SMAnchor.split_gap_free_five
#print axioms SMAnchor.spacetime_mirror_keeps
#print axioms SMAnchor.spacetime_corner_spacing
#print axioms SMAnchor.spacetime_corner_shortest
#print axioms SMAnchor.spacetime_corner_widest
#print axioms SMAnchor.spacetime_spacing_bound
#print axioms SMAnchor.spacetime_spacing_unique
#print axioms SMAnchor.known_particles_no_meeting
#print axioms SMAnchor.strength_gap_measured
#print axioms SMAnchor.extra_slopes_no_meeting
#print axioms SMAnchor.extra_field_no_meeting
#print axioms SMAnchor.spacetime_tick_nearest
#print axioms SMAnchor.spacetime_tick_mirrors
#print axioms SMAnchor.spacetime_tick_charge
#print axioms SMAnchor.spacetime_family_lists
#print axioms SMAnchor.spacetime_tick_masses
#print axioms SMAnchor.spacetime_tick_pairs
#print axioms SMAnchor.spacetime_five
#print axioms SMAnchor.split_ruler_one_first
#print axioms SMAnchor.split_ruler_one_last
#print axioms SMAnchor.split_ruler_one_two
#print axioms SMAnchor.split_ruler_two_one
#print axioms SMAnchor.split_gap_free_time
#print axioms SMAnchor.split_gap_free_spacetime
#print axioms SMAnchor.split_time_lists
#print axioms SMAnchor.spacetime_tick_corner
#print axioms SMAnchor.spacetime_middle_corner
#print axioms SMAnchor.spacetime_corner_triples
#print axioms SMAnchor.spacetime_corner_cubic
#print axioms SMAnchor.spacetime_corner_cubic_odd
#print axioms SMAnchor.spacetime_light_tick
#print axioms SMAnchor.spacetime_light_corner
#print axioms SMAnchor.spacetime_light_bound
#print axioms SMAnchor.spacetime_light_unique
#print axioms SMAnchor.block_ruler_split
#print axioms SMAnchor.block_ruler_symm
#print axioms SMAnchor.block_gap_free_split
#print axioms SMAnchor.axion_rule_iff
#print axioms SMAnchor.axion_ruler_parts
#print axioms SMAnchor.block_gap_free_iff
#print axioms SMAnchor.block_gap_free_swap
#print axioms SMAnchor.block_gap_free_one
#print axioms SMAnchor.block_gap_free_two_scales
#print axioms SMAnchor.block_gap_free_charge
#print axioms SMAnchor.block_gap_free_any_charge
#print axioms SMAnchor.axion_gap_free_above
#print axioms SMAnchor.axion_gap_free_six
#print axioms SMAnchor.block_ruler_one_place
#print axioms SMAnchor.axion_gap_free_below
#print axioms SMAnchor.axion_higgs_list
#print axioms SMAnchor.axion_light_number
#print axioms SMAnchor.axion_light_below
#print axioms SMAnchor.axion_light_above
#print axioms SMAnchor.axion_phase_fields
#print axioms SMAnchor.axion_phase_ruler
#print axioms SMAnchor.axion_same_below_iff
#print axioms SMAnchor.axion_gap_free_once
#print axioms SMAnchor.axion_gap_free_form
#print axioms SMAnchor.axion_time_every_form
#print axioms SMAnchor.block_seen_of_gap_free
#print axioms SMAnchor.block_seen_first_only
#print axioms SMAnchor.axion_seen_above
#print axioms SMAnchor.axion_seen_below
#print axioms SMAnchor.axion_seen_light
#print axioms SMAnchor.content_stack
#print axioms SMAnchor.content_copies_add
#print axioms SMAnchor.families_every_number
#print axioms SMAnchor.weakPair_mulVec
#print axioms SMAnchor.massTerm_act
#print axioms SMAnchor.massTerm_any
#print axioms SMAnchor.strengths_every_three
#print axioms SMAnchor.group_leaves_open
#print axioms SMAnchor.demand_side_by_side
#print axioms SMAnchor.demands_without_a_cap
#print axioms SMAnchor.demands_that_count
#print axioms SMAnchor.every_data_has_a_rule
#print axioms SMAnchor.few_data_have_short_rules
#print axioms SMAnchor.one_text_is_never_ruled_out
#print axioms SMAnchor.no_rule_cannot_be_proved
#print axioms SMAnchor.true_but_never_proved
#print axioms SMAnchor.each_length_has_a_method
#print axioms SMAnchor.no_test_for_rules
#print axioms SMAnchor.no_method_finds_shortest_rules
#print axioms SMAnchor.search_finds_a_rule
#print axioms SMAnchor.time_limit_settles_it
#print axioms SMAnchor.search_has_no_deadline
#print axioms SMAnchor.one_language_is_shortest
#print axioms SMAnchor.measured_values_meet_demands
#print axioms SMAnchor.counts_miss_the_masses
#print axioms SMAnchor.counts_that_fix_a_mass_jump
#print axioms SMAnchor.endless_counts_fix_without_jump
#print axioms SMAnchor.leftover_symmetry_misses_masses
#print axioms SMAnchor.quarks_leave_one_phase
#print axioms SMAnchor.fourth_powers_two_masses
#print axioms SMAnchor.lowest_point_rests
#print axioms SMAnchor.fourth_powers_no_mixing
#print axioms SMAnchor.energy_blind_to_mixing
#print axioms SMAnchor.fourth_powers_leave_three_open
#print axioms SMAnchor.few_masses_from_low_powers
#print axioms SMAnchor.energy_treats_families_alike
#print axioms SMAnchor.any_masses_from_some_energy
#print axioms SMAnchor.determinants_let_any_masses_rest
#print axioms SMAnchor.three_numbers_cannot_all_rest
#print axioms SMAnchor.steady_ratios_forbid_mixing
#print axioms SMAnchor.rest_needs_equal_gaps
#print axioms SMAnchor.equal_gaps_can_rest
#print axioms SMAnchor.one_loop_rests_only_when_empty
#print axioms SMAnchor.product_table_only_scales
#print axioms SMAnchor.product_keeps_its_ratios
#print axioms SMAnchor.steady_numbers_follow_two_ratios
#print axioms SMAnchor.product_ratios_are_steady
#print axioms SMAnchor.mixing_ratio_is_steady
#print axioms SMAnchor.four_families_allow_more
#print axioms SMAnchor.other_theories_leave_nothing_steady
#print axioms SMAnchor.steady_numbers_are_made_of_two_ratios
#print axioms SMAnchor.lepton_gaps_keep_their_ratio
#print axioms SMAnchor.lepton_gap_ratio_is_steady
#print axioms SMAnchor.lepton_mass_numbers_follow_one_ratio
#print axioms SMAnchor.koide_number_grows
#print axioms SMAnchor.neutrino_table_only_stretches
#print axioms SMAnchor.massless_neutrino_stays_massless
#print axioms SMAnchor.weighted_neutrino_table_only_scales
#print axioms SMAnchor.supersymmetric_neutrinos_keep_ratios
#print axioms SMAnchor.standard_model_allows_at_most_two_equations
#print axioms SMAnchor.two_equations_are_possible
#print axioms SMAnchor.equations_follow_two_ratios
#print axioms SMAnchor.other_theories_allow_no_equation
#print axioms SMAnchor.lepton_masses_allow_at_most_one_equation
#print axioms SMAnchor.one_lepton_equation_is_possible
#print axioms SMAnchor.lepton_equations_follow_one_ratio
#print axioms SMAnchor.five_numbers_are_steady
#print axioms SMAnchor.rules_without_one_group_are_few
#print axioms SMAnchor.separate_rules_are_at_most_five
#print axioms SMAnchor.as_many_rules_are_possible
#print axioms SMAnchor.rules_without_one_group_follow_five_numbers
#print axioms SMAnchor.rules_for_every_list_of_particles
#print axioms SMAnchor.a_sixth_number_names_all_groups
#print axioms SMAnchor.no_product_is_right_at_every_energy
#print axioms SMAnchor.no_product_keeps_its_value
#print axioms SMAnchor.two_products_can_be_right
#print axioms SMAnchor.worlds_like_ours_have_masses
#print axioms SMAnchor.loop_tones_are_whole_numbers
#print axioms SMAnchor.flat_tones_come_in_steps
#print axioms SMAnchor.electron_muon_tau_are_no_flat_tones
#print axioms SMAnchor.swaps_allow_two_signs
#print axioms SMAnchor.koide_is_about_zeros
#print axioms SMAnchor.steady_rules_fix_no_product
#print axioms SMAnchor.no_products_hold_together
#print axioms SMAnchor.every_number_needs_a_basic_one
#print axioms SMAnchor.every_size_needs_a_basic_one
#print axioms SMAnchor.strengths_keep_no_product
#print axioms SMAnchor.strengths_need_basic_numbers
#print axioms SMAnchor.lepton_ratios_keep_no_product
#print axioms SMAnchor.every_mass_ratio_is_changing
#print axioms SMAnchor.no_rule_sets_a_mass_ratio
#print axioms SMAnchor.no_rule_sets_a_mass
#print axioms SMAnchor.ratio_rests_only_at_equal_paces
#print axioms SMAnchor.small_additions_leave_ratios_moving
#print axioms SMAnchor.slope_vanishes_exactly_at_definite_mass
#print axioms SMAnchor.every_list_of_masses_fits_on_one_ball
#print axioms SMAnchor.different_masses_need_special_directions
#print axioms SMAnchor.special_directions_suffice
#print axioms SMAnchor.energy_of_a_wave
#print axioms SMAnchor.zeros_cost_energy
#print axioms SMAnchor.energy_counts_the_zero_planes
#print axioms SMAnchor.ball_volume_vanishes_at_negative_even
#print axioms SMAnchor.antimatter_differs_needs_three_directions
#print axioms SMAnchor.three_directions_tell_antimatter_apart
#print axioms SMAnchor.both_heights_kept_iff_like_antimatter
#print axioms SMAnchor.new_masses_sit_between_the_old
#print axioms SMAnchor.zeros_move_to_the_equator
#print axioms SMAnchor.any_values_at_one_energy
#print axioms SMAnchor.one_energy_fixes_the_others
#print axioms SMAnchor.the_law_names_no_energy
#print axioms SMAnchor.lepton_ratio_is_nearly_steady
#print axioms SMAnchor.quark_ratio_is_nearly_steady
#print axioms SMAnchor.numbers_never_come_back
#print axioms SMAnchor.two_partners_leave_two_windows
#print axioms SMAnchor.three_masses_leave_no_gap
#print axioms SMAnchor.same_rule_gives_a_band
#print axioms SMAnchor.separate_masses_need_special_ticks
#print axioms SMAnchor.special_ticks_can_give_any_masses
#print axioms SMAnchor.equal_links_end_as_squares
#print axioms SMAnchor.equal_ties_leave_one_giant
#print axioms SMAnchor.endless_ties_can_give_any_giants
#print axioms SMAnchor.masses_follow_the_own_values
#print axioms SMAnchor.fading_rule_gives_a_ladder
#print axioms SMAnchor.masses_are_zeros_of_a_growing_polynomial
#print axioms SMAnchor.linked_ticks_give_different_masses
#print axioms SMAnchor.every_tick_moves_every_mass
#print axioms SMAnchor.a_mass_stays_within_the_next_tie
#print axioms SMAnchor.a_special_first_tick_leaves_a_steady_mass
#print axioms SMAnchor.any_different_masses_from_linked_ticks
#print axioms SMAnchor.famous_polynomials_build_themselves
#print axioms SMAnchor.simplest_ties_know_the_primes
#print axioms SMAnchor.each_tick_splits_a_prime
#print axioms SMAnchor.primes_per_tick_leave_no_big_gap
#print axioms SMAnchor.clocks_agree_only_at_the_top
#print axioms SMAnchor.loops_of_primes_and_their_clocks
#print axioms SMAnchor.cost_of_a_tick_counts_clocks_at_the_top
#print axioms SMAnchor.new_clocks_start_when_no_hand_is_up
#print axioms SMAnchor.masses_of_all_primes_return_together
#print axioms SMAnchor.alignment_rates_are_not_our_masses
#print axioms SMAnchor.all_clocks_are_up_once_a_full_round
#print axioms SMAnchor.costs_of_all_clocks_at_the_top
#print axioms SMAnchor.shuffles_are_clocks
#print axioms SMAnchor.whole_steps_are_not_our_masses
#print axioms SMAnchor.full_rounds_and_shuffle_counts_fail
#print axioms SMAnchor.counts_for_the_muon_start_at_82
#print axioms SMAnchor.saving_factor_of_a_stretch
#print axioms SMAnchor.raw_saving_of_a_tick
#print axioms SMAnchor.rescaled_saving_of_a_tick
#print axioms SMAnchor.raw_saving_at_a_full_alignment
#print axioms SMAnchor.raw_saving_is_the_log_of_a_whole_number
#print axioms SMAnchor.one_distance_needs_a_huge_rank
#print axioms SMAnchor.free_whole_numbers_fit_any_ratios
#print axioms SMAnchor.lepton_masses_need_a_lopsided_table
#print axioms SMAnchor.savings_pin_every_tick
#print axioms SMAnchor.savings_need_the_earlier_tick
#print axioms SMAnchor.divisibility_shuffle_fixes_small_numbers
#print axioms SMAnchor.divisibility_shuffle_keeps_primes
#print axioms SMAnchor.divisibility_shuffle_moves_only_with_a_prime
#print axioms SMAnchor.divisibility_shuffle_takes_multiples_along
#print axioms SMAnchor.two_large_primes_can_trade_places
#print axioms SMAnchor.divisibility_shuffle_fixes_smooth_numbers
#print axioms SMAnchor.divisibility_shuffle_fixes_powers_of_two
#print axioms SMAnchor.doubling_keeps_the_number_of_ones
#print axioms SMAnchor.equally_long_ticks_are_not_aligned
#print axioms SMAnchor.exchange_moves_two_digits
#print axioms SMAnchor.no_digit_exchange_keeps_alignments
#print axioms SMAnchor.whole_number_leptons_need_285101
#print axioms SMAnchor.swappable_copies_have_two_values
#print axioms SMAnchor.swappable_families_have_two_masses
#print axioms SMAnchor.one_swap_keeps_the_difference
#print axioms SMAnchor.one_swap_allows_any_three_values
#print axioms SMAnchor.no_favourite_leaves_one_function
#print axioms SMAnchor.square_root_ties_have_no_favourite
#print axioms SMAnchor.masses_rest_like_equal_charges
#print axioms SMAnchor.no_favourite_leaves_no_big_gap
#print axioms SMAnchor.tenth_powers_leave_a_mass_open
#print axioms SMAnchor.twelfth_powers_can_fix_three_masses
#print axioms SMAnchor.seventh_powers_leave_a_mass_open
#print axioms SMAnchor.eighth_powers_can_fix_three_masses
#print axioms SMAnchor.fourteenth_powers_leave_the_mixing_open
#print axioms SMAnchor.sixteenth_powers_can_fix_masses_and_mixing
#print axioms SMAnchor.small_numbers_keep_zeros_together
#print axioms SMAnchor.electron_and_tau_need_a_large_number
#print axioms SMAnchor.three_leptons_need_a_larger_number
#print axioms SMAnchor.energy_for_three_leptons_has_large_numbers
#print axioms SMAnchor.large_numbers_fit_any_masses

/-! ### What `cglDensity` uses

`#print axioms` does not say which theorems a proof uses. This walks the constants that the type and the value of
`LinnikCGLDensity.cglDensity` mention, transitively, as `scripts/lean/DeadCode.lean` walks them (without its `.ilean`
step: the proof term is what the kernel checks). It fails if the walk misses `LinnikCGLHB101.prop31` or
`LinnikFourth.fourth_moment`, which the proof does use, or if it reaches the zero-free half-plane
`Eis.LFunction_ne_zero_of_re_gt` or any other declaration of its module `DirichletCharHalfPlane`, which is in the
theorem's import cone (formalisations/chen-gupta-li-density.md, "An audit of the chain"). It lists the modules
whose declarations the proof uses. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[``LinnikCGLDensity.cglDensity]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    stack := stack ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then stack := stack ++ v.getUsedConstants
    if let .inductInfo v := ci then stack := stack ++ v.ctors.toArray
  let mut mods : Std.HashSet Name := {}
  for c in seen do
    if let some i := env.getModuleIdxFor? c then mods := mods.insert modNames[i.toNat]!
  for c in [``LinnikCGLHB101.prop31, ``LinnikFourth.fourth_moment] do
    unless seen.contains c do throwError "the walk from cglDensity misses {c}, which its proof uses"
  if seen.contains ``Eis.LFunction_ne_zero_of_re_gt || mods.contains `DirichletCharHalfPlane then
    throwError "LinnikCGLDensity.cglDensity uses the zero-free half-plane (module DirichletCharHalfPlane)"
  let ext := [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient,
    `ImportGraph, `PrimeNumberTheoremAnd]
  let lib := (mods.toList.filter fun m => !ext.contains m.getRoot).map toString |>.toArray.qsort
    (fun a b => decide (a < b))
  let pnt := (mods.toList.filter fun m => m.getRoot == `PrimeNumberTheoremAnd).map toString |>.toArray.qsort
    (fun a b => decide (a < b))
  logInfo m!"LinnikCGLDensity.cglDensity uses {seen.size} constants from {mods.size} modules: {pnt.size} of \
    PrimeNumberTheoremAnd's, {pnt.toList}, and {lib.size} of the library's, none of them DirichletCharHalfPlane, \
    {lib.toList}"
