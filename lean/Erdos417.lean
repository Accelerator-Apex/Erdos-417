import Erdos417.HY_LemmaMAD
import Erdos417.JO_Headline
import Erdos417.LemmaAFF
import Erdos417.LemmaCAP
import Erdos417.CertI8Room
import Erdos417.BoundTop_Final
import Erdos417.I6Final2
import Erdos417.PL_Plasma
import Erdos417.FC_Erdos417
import Erdos417.VpRegularProof
import Erdos417.BoundFinal
import Erdos417.PointwiseLossProof
import Erdos417.CertI8C
import Erdos417.FactM
import Erdos417.AvgLossProof
import Erdos417.TailBCData
import Erdos417.TailBoundBCNum
import Erdos417.TailLayer
import Erdos417.LossLinkV2
import Erdos417.LossLinkProof
import Erdos417.TailBoundBC
import Erdos417.TailBound
import Erdos417.CertI8X
import Erdos417.CertI8Z
import Erdos417.BoundMiddle
import Erdos417.LPWorldProof
import Erdos417.RRange
import Erdos417.Theorem1A
/-
# Erdős #417: master root file (agent Chopper, 25 Dec 2026)

Imports every `Erdos417/*.lean` file (all except `LimitPoints.lean.unused`), so that
`lake build Erdos417` checks the whole tree together. See `Erdos417/LEAN_MANIFEST.md`.
-/
-- reduction (unconditional) and gap (c)
import Erdos417.Reduction
import Erdos417.Final
import Erdos417.L73
import Erdos417.Unconditional
import Erdos417.F0
-- the 1.1992347 bound
import Erdos417.Bound
import Erdos417.BoundLemmas
import Erdos417.Competition
import Erdos417.Dilation
import Erdos417.WeakDuality
-- conditional NO (Theorem 1) and its inputs
import Erdos417.WPrime
import Erdos417.Theorem1Logic
import Erdos417.CertI8
import Erdos417.Theorem1LogicV2
import Erdos417.CertI8V2
import Erdos417.LemmaSCore
import Erdos417.LemmaSCut
import Erdos417.SieveCore
import Erdos417.LemmaBC
import Erdos417.MatchingM
import Erdos417.Rigidity
import Erdos417.LemmaZReduction
import Erdos417.I6Structure
import Erdos417.I6Bounds
import Erdos417.I6Tail
import Erdos417.KernelReg
import Erdos417.LemmaXCore
import Erdos417.Bonferroni
import Erdos417.C1Mertens
import Erdos417.ExpThresholds
import Erdos417.I8T_Tailfix
import Erdos417.Step7_Closure
import Erdos417.Step7_Closure2
import Erdos417.I8T_Ex37
import Erdos417.Step7_Closure3

-- headline results
#print axioms OAI.TotientAsymptotic.Erdos417F.erdos417_unconditional
#print axioms OAI.TotientAsymptotic.Erdos417F.R_eq_A_f0_div
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.theorem1_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.theorem1_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.i8_of_bounds
#print axioms OAI.TotientAsymptotic.Erdos417F.R_mem_Icc
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.theorem1V2
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16Union.theorem1V2_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H12Mixed.theorem1V2_numeric
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.H16UnionTail.arith_fails
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_bound_of_A_f0_lower
#print axioms OAI.TotientAsymptotic.doubling_transport
#print axioms OAI.TotientAsymptotic.Erdos417F.dilation_share
#print axioms OAI.TotientAsymptotic.competition_lemma
#print axioms OAI.TotientAsymptotic.layer_step
#print axioms Erdos417WeakDuality.bound_from_dual
#print axioms Erdos417LemmaSCut.lemmaS
#print axioms Erdos417LemmaZ.lemmaZ_reduction
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.i6RepA_of_data
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Data.theorem1_of_I6pieces
#print axioms OAI.TotientAsymptotic.Erdos417F.tail_bound_of_split
#print axioms OAI.TotientAsymptotic.Erdos417F.I6Configs.regular_toFamilies
#print axioms Erdos417LemmaX.lemmaX_core
#print axioms Erdos417Bonferroni.bonferroni2
#print axioms Erdos417C1.box_mass
#print axioms Erdos417Exp.lemma52
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_A_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Tailfix_N_h28.theorem1A_room_d100
#print axioms Step7.closure_k22
#print axioms Step7b.closure_k22_cert
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_A_h28.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.Ex37_N_h28.theorem1A_room_d100
#print axioms Step7c.closure_ge28
