import Game.Levels.FiniteInfinite.L01_FinBound
import Game.Levels.FiniteInfinite.L02_FinZero
import Game.Levels.FiniteInfinite.L03_FinFinite
import Game.Levels.FiniteInfinite.L04_FinCard
import Game.Levels.FiniteInfinite.L05_FiniteNumbering
import Game.Levels.FiniteInfinite.L06_RemoveForward
import Game.Levels.FiniteInfinite.L07_RemoveBackward
import Game.Levels.FiniteInfinite.L08_RemovePairValue
import Game.Levels.FiniteInfinite.L09_RemovePairLeft
import Game.Levels.FiniteInfinite.L10_RemovePairRight
import Game.Levels.FiniteInfinite.L11_SkipNumber
import Game.Levels.FiniteInfinite.L12_SmallerEquiv
import Game.Levels.FiniteInfinite.L13_SizeZero
import Game.Levels.FiniteInfinite.L14_SizeSuccSucc
import Game.Levels.FiniteInfinite.L15_SizeStep
import Game.Levels.FiniteInfinite.L16_FinEquivSize
import Game.Levels.FiniteInfinite.L17_NumberingUnique
import Game.Levels.FiniteInfinite.L18_CardCongr
import Game.Levels.FiniteInfinite.L19_InclusionInjective
import Game.Levels.FiniteInfinite.L20_SubsetFinite
import Game.Levels.FiniteInfinite.L21_SubsetCardLe
import Game.Levels.FiniteInfinite.L22_InclusionNotSurj
import Game.Levels.FiniteInfinite.L23_SubsetCardLt
import Game.Levels.FiniteInfinite.L24_FinSubsetNumbering
import Game.Levels.FiniteInfinite.L25_ToRangeSurj
import Game.Levels.FiniteInfinite.L26_RangeFinite
import Game.Levels.FiniteInfinite.L27_NoEquivProper
import Game.Levels.FiniteInfinite.L28_DoublePosValue
import Game.Levels.FiniteInfinite.L29_DoubleEvensValue
import Game.Levels.FiniteInfinite.L30_DoubleEvensInj
import Game.Levels.FiniteInfinite.L31_DoubleEvensSurj
import Game.Levels.FiniteInfinite.L32_DoubleEvensBij
import Game.Levels.FiniteInfinite.L33_OneNotEven
import Game.Levels.FiniteInfinite.L34_EvensProper
import Game.Levels.FiniteInfinite.L35_DedekindInfinite
import Game.Levels.FiniteInfinite.L36_PosNatInfinite
import Game.Levels.FiniteInfinite.L37_Exercise178
import Game.Levels.FiniteInfinite.L38_TriplePairCards
import Game.Levels.FiniteInfinite.L39_TriplePairNoEquiv
import Game.Levels.FiniteInfinite.L40_ToRangeInjective
import Game.Levels.FiniteInfinite.L41_ToRangeEquiv
import Game.Levels.FiniteInfinite.L42_FiniteSelfSurj
import Game.Levels.FiniteInfinite.L43_Exercise179
import Game.Levels.FiniteInfinite.L44_SuccInj
import Game.Levels.FiniteInfinite.L45_SuccNotSurj

World "FiniteInfinite"
Title "第17回　有限集合と無限集合"
Introduction "
番号付け、要素数の一意性、有限集合の部分集合と像、無限集合を学びます。
"
Conclusion "
有限集合では自分自身への単射は全射でした。自然数の後者写像では 0 が取り残され、この性質が破れます。

次に学べるのは第18回「濃度と全単射」です。
"
