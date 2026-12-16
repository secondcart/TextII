import Game.Levels.UncountableSets.L01_ZeroSeq
import Game.Levels.UncountableSets.L02_Alternating
import Game.Levels.UncountableSets.L03_BitsNonempty
import Game.Levels.UncountableSets.L04_FlipNe
import Game.Levels.UncountableSets.L05_DiagonalDigit
import Game.Levels.UncountableSets.L06_DiagonalNe
import Game.Levels.UncountableSets.L07_NoSurj
import Game.Levels.UncountableSets.L08_BitsUncountable
import Game.Levels.UncountableSets.L09_Transfer
import Game.Levels.UncountableSets.L10_DigitBounds
import Game.Levels.UncountableSets.L11_GeoSummable
import Game.Levels.UncountableSets.L12_WeightSummable
import Game.Levels.UncountableSets.L13_WeightNonneg
import Game.Levels.UncountableSets.L14_TermNonneg
import Game.Levels.UncountableSets.L15_TermLe
import Game.Levels.UncountableSets.L16_TermSummable
import Game.Levels.UncountableSets.L17_WeightSum
import Game.Levels.UncountableSets.L18_TernaryBounds
import Game.Levels.UncountableSets.L19_TailValue
import Game.Levels.UncountableSets.L20_TermShift
import Game.Levels.UncountableSets.L21_TailSum
import Game.Levels.UncountableSets.L22_HeadTail
import Game.Levels.UncountableSets.L23_HeadZero
import Game.Levels.UncountableSets.L24_HeadOne
import Game.Levels.UncountableSets.L25_HeadMixed
import Game.Levels.UncountableSets.L26_HeadEq
import Game.Levels.UncountableSets.L27_TailEq
import Game.Levels.UncountableSets.L28_DigitStep
import Game.Levels.UncountableSets.L29_DigitEq
import Game.Levels.UncountableSets.L30_TernaryInj
import Game.Levels.UncountableSets.L31_RealsUncountable
import Game.Levels.UncountableSets.L32_IntervalInj
import Game.Levels.UncountableSets.L33_IntervalUncountable
import Game.Levels.UncountableSets.L34_NatRealInj
import Game.Levels.UncountableSets.L35_NatRealStrict
import Game.Levels.UncountableSets.L36_RatRealsCountable
import Game.Levels.UncountableSets.L37_RatIrratUnion
import Game.Levels.UncountableSets.L38_IrratUncountable
import Game.Levels.UncountableSets.L39_BitsMem
import Game.Levels.UncountableSets.L40_BitsRoundTrip
import Game.Levels.UncountableSets.L41_SetRoundTrip
import Game.Levels.UncountableSets.L42_BitsSetSize
import Game.Levels.UncountableSets.L43_DiagonalSet
import Game.Levels.UncountableSets.L44_PowersetUncountable

World "UncountableSets"
Title "第20回　非可算集合"
Introduction "
第1〜9問では二値列の列挙から漏れる列を作ります。第10〜30問では、三進小数の桁を 0 と 2 に限り、二値列を実数に移しても区別できることを示します。第11〜22問は、等比級数・比較判定法・和の分解について用意した補題を使い、各桁の寄与を調べます。第31問以降で実数、無理数、自然数の冪集合の大きさを比べます。
"
Conclusion "
二値列の対角成分を反転すると、どの行とも異なる列ができました。二本の列を一本にまとめれば、平面と直線の大きさも比べられます。

この続きを学ぶには、[第29回「発展演習：可算性と濃度」](../advancedexercises) に進んでください。第28回は数の構成と同型も復習する別のコースです。
"
