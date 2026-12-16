import Game.Levels.ChoiceAxiom.L01_ChoiceCondition
import Game.Levels.ChoiceAxiom.L02_SampleChoice
import Game.Levels.ChoiceAxiom.L03_NoChoiceWithEmpty
import Game.Levels.ChoiceAxiom.L04_EmptyFamily
import Game.Levels.ChoiceAxiom.L05_ChooseFromValid
import Game.Levels.ChoiceAxiom.L06_ChoiceExists
import Game.Levels.ChoiceAxiom.L07_IntoUnion
import Game.Levels.ChoiceAxiom.L08_UnionCodomain
import Game.Levels.ChoiceAxiom.L09_FiniteZero
import Game.Levels.ChoiceAxiom.L10_ConsValid
import Game.Levels.ChoiceAxiom.L11_FiniteStep
import Game.Levels.ChoiceAxiom.L12_FiniteChoice
import Game.Levels.ChoiceAxiom.L13_NatLeast
import Game.Levels.ChoiceAxiom.L14_Midpoint
import Game.Levels.ChoiceAxiom.L15_CountableChoice
import Game.Levels.ChoiceAxiom.L16_AdjacentChoice
import Game.Levels.ChoiceAxiom.L17_AdjacentInj
import Game.Levels.ChoiceAxiom.L18_IntNoLeast
import Game.Levels.ChoiceAxiom.L19_HalfPositive
import Game.Levels.ChoiceAxiom.L20_PositiveIntervalNoLeast
import Game.Levels.ChoiceAxiom.L21_UnitIntervalHalf
import Game.Levels.ChoiceAxiom.L22_UnitIntervalNotWellOrdered
import Game.Levels.ChoiceAxiom.L23_ProperThreeEmpty
import Game.Levels.ChoiceAxiom.L24_ChainComparable
import Game.Levels.ChoiceAxiom.L25_ChainMaximalUpper
import Game.Levels.ChoiceAxiom.L26_FiniteChainMaximal
import Game.Levels.ChoiceAxiom.L27_ProperChainBound
import Game.Levels.ChoiceAxiom.L28_ProperThreeMaximal
import Game.Levels.ChoiceAxiom.L29_LeastChoiceSpec
import Game.Levels.ChoiceAxiom.L30_LeastChoiceValid
import Game.Levels.ChoiceAxiom.L31_LeastUnique
import Game.Levels.ChoiceAxiom.L32_ChoiceFromLeast
import Game.Levels.ChoiceAxiom.L33_ZeroIdeal
import Game.Levels.ChoiceAxiom.L34_IdealUnionZero
import Game.Levels.ChoiceAxiom.L35_IdealUnionAdd
import Game.Levels.ChoiceAxiom.L36_IdealUnionMul
import Game.Levels.ChoiceAxiom.L37_IdealUnionNotOne
import Game.Levels.ChoiceAxiom.L38_ChainUnionProper
import Game.Levels.ChoiceAxiom.L39_IdealUnionBound
import Game.Levels.ChoiceAxiom.L40_NonChainUnion
import Game.Levels.ChoiceAxiom.L41_IdealChainBound
import Game.Levels.ChoiceAxiom.L42_MaximalIdeal

World "ChoiceAxiom"
Title "第24回　選択公理"
Introduction "
選択関数、有限選択、整列順序、Zorn の補題を学びます。後半は極大イデアルの発展問題です。
"
Conclusion "
鎖の二元を比較できることが、和集合で演算の閉性を示す鍵でした。極大イデアルの議論でこの一手を確かめましょう。

ほかのテーマも学びたいときは、マップから開いている回を選んでください。
"
