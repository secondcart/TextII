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
有理数には番号を振れました。実数にも、自然数を使って重複なく番号を振れるでしょうか。閉区間 `[0, 1]` に限ったらどうでしょう。

まず、0 と 1 が無限に続く列をすべて並べようとした人に、表から漏れた列を一本返す方法を考えます。次に、異なる列を異なる実数に移すために、三進展開の桁を 0 と 2 に限ります。

第11〜22問では、級数の一般則を証明済みの補題として使えます。最後に、二値列を集合として読むと対角線に何が見えるかを調べます。第8・30・44問には紙で考える課題があります。
"
Conclusion "
### どの表からも一本が漏れる
第 n 行の第 n 成分を反転して並べると、どの行を指されても、その行番号と同じ位置で違いを示せます。二値列全体を漏れなく並べることはできません。

### 先頭の違いが消えない理由
二進小数の 0.1000… と 0.0111… は同じ値です。三進展開で 0 と 2 だけを使うと、先頭の桁によって値は `[0, 1/3]` と `[2/3, 1]` に分かれます。値が等しければ先頭が一致し、それを取り除いても尾部の値は一致します。成分番号についての帰納法で単射性を示しました。

### 実数と無理数
二値列全体から閉区間 `[0, 1]` へ単射があるので、この区間も実数全体も非可算です。有理数は可算ですから、残る無理数まで可算なら実数全体も可算になってしまいます。

### 二値列と冪集合
1 の位置を集めると自然数の部分集合になり、所属を調べれば元の列が戻ります。したがって自然数の冪集合も非可算です。反転した対角列は、自分の番号を含まない行の番号を集めた集合に対応します。

### 排中律と古典的選択
第7問の反転による証明には排中律も選択公理も要りません。第8問では可算性から列挙を得る第19回の定理を使い、その Lean での証明は `Classical.choice` に依存します。第37問の `by_cases` では排中律を使い、第40問で導入した `TextII.setToBits` では任意の集合への所属を古典論理で判定しました。これは今回の実装で使った原理の記録です。

二本の列を一本にまとめ、平面と直線の濃度を比べる話は[第29回「発展演習：可算性と濃度」](../advancedexercises) に続きます。第28回は数の構成と同型も復習する別のコースです。
"
