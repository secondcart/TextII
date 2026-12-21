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
import Game.Levels.FiniteInfinite.L33_ExistsNonEven
import Game.Levels.FiniteInfinite.L34_EvensProper
import Game.Levels.FiniteInfinite.L35_DedekindInfinite
import Game.Levels.FiniteInfinite.L36_PosNatInfinite
import Game.Levels.FiniteInfinite.L37_FinThreeNotEquivTwo
import Game.Levels.FiniteInfinite.L38_TriplePairCards
import Game.Levels.FiniteInfinite.L39_TriplePairNoEquiv
import Game.Levels.FiniteInfinite.L40_ToRangeInjective
import Game.Levels.FiniteInfinite.L41_ToRangeEquiv
import Game.Levels.FiniteInfinite.L42_FiniteSelfSurj
import Game.Levels.FiniteInfinite.L43_FinSelfSurjective
import Game.Levels.FiniteInfinite.L44_SuccInj
import Game.Levels.FiniteInfinite.L45_SuccNotSurj

World "FiniteInfinite"
Title "第17回　有限集合と無限集合"
Introduction "
自分自身の真部分集合と一対一に対応できる集合は、有限でしょうか。例えば、正の自然数を一つおきに残すと、もとの集合より小さくなったと言えるでしょうか。

まず、同じ集合に二通りの番号を付けても個数が変わらない理由を考えます。対応する一組を取り除き、残りの番号を詰め直す操作が帰納法の鍵です。次に、部分集合と写像の像を調べて、有限性がどこで必要になるかを見極めます。

反例は自分で選んでみましょう。入力例と異なる元を選んだ場合、その後のヒントが表示されなくても、正しい証明ならクリアできます。
"

Conclusion "
### 数え方を変えても個数は同じ
`Fin m` と `Fin n` の間に全単射があれば、対応する一組を取り除いて番号を詰め直せます。空の場合を出発点に帰納法を使い、`m = n` を示しました。同じ集合に二通りの番号を振っても個数は変わりません。

### 部分集合と像の有限性
部分集合から全体への包含写像は単射です。全体が有限なら部分集合も有限で、真部分集合の要素数は全体より小さくなります。一方、定義域から像への写像は全射です。定義域が有限なら、終域が無限でも像は有限です。

### 真部分集合と対応できるとき
正の自然数を 2 倍すると、正の偶数全体と一対一に対応します。正の偶数は真部分集合なので、正の自然数全体は Dedekind 無限です。有限なら要素数が等しいことと小さいことが同時に起きてしまいます。これが冒頭の問いに対する答えです。

### 自己写像と取り残される元
有限集合の自己単射は、全体と像の間に全単射を作ります。像が真部分集合になることはできないので、全射でもあります。自然数の後続写像は単射ですが、0 に届きません。終域を正の自然数に絞ると、同じ規則で全単射になります。

### 排中律と古典的選択
第42問では `by_contra` で排中律を使いました。第5・24・27問の `Fintype.ofFinite` は列挙データを、第36・41問の `Equiv.ofBijective` は逆写像を得るために古典的選択を使います。第16・35問も、Lean で利用した補題を通して `Classical.choice` に依存します。これはこの実装が使う公理の記録で、同じ結論のすべての証明に選択公理が必要だという意味ではありません。

次に学べるのは第18回「濃度と全単射」です。
"
