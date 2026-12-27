import Game.Levels.StructureIsomorphisms.L01_ShiftLeftInv
import Game.Levels.StructureIsomorphisms.L02_ShiftRightInv
import Game.Levels.StructureIsomorphisms.L03_ShiftBijective
import Game.Levels.StructureIsomorphisms.L04_ShiftInverse
import Game.Levels.StructureIsomorphisms.L05_ShiftNotAdd
import Game.Levels.StructureIsomorphisms.L06_ShiftMonotone
import Game.Levels.StructureIsomorphisms.L07_ShiftOrderIff
import Game.Levels.StructureIsomorphisms.L08_ShiftOrderIsoApply
import Game.Levels.StructureIsomorphisms.L09_EqOrderPartial
import Game.Levels.StructureIsomorphisms.L10_ChainOrderRefl
import Game.Levels.StructureIsomorphisms.L11_ChainOrderAntisymm
import Game.Levels.StructureIsomorphisms.L12_ChainOrderTrans
import Game.Levels.StructureIsomorphisms.L13_IdPreservesOrder
import Game.Levels.StructureIsomorphisms.L14_IdReverseNotPreserving
import Game.Levels.StructureIsomorphisms.L15_ReflectsOrder
import Game.Levels.StructureIsomorphisms.L16_InverseMonotone
import Game.Levels.StructureIsomorphisms.L17_EvenSix
import Game.Levels.StructureIsomorphisms.L18_EvenAddClosed
import Game.Levels.StructureIsomorphisms.L19_EvenDoubleInj
import Game.Levels.StructureIsomorphisms.L20_EvenDoubleSurj
import Game.Levels.StructureIsomorphisms.L21_EvenDoubleBijective
import Game.Levels.StructureIsomorphisms.L22_EvenDoubleAdd
import Game.Levels.StructureIsomorphisms.L23_InversePreservesAdd
import Game.Levels.StructureIsomorphisms.L24_EvenInverseAdd
import Game.Levels.StructureIsomorphisms.L25_EvenAddIsoMap
import Game.Levels.StructureIsomorphisms.L26_DoubleNotMul
import Game.Levels.StructureIsomorphisms.L27_OneNotEven
import Game.Levels.StructureIsomorphisms.L28_MulUnitImage
import Game.Levels.StructureIsomorphisms.L29_NoMulSurj
import Game.Levels.StructureIsomorphisms.L30_NoMultiplicativeBijection
import Game.Levels.StructureIsomorphisms.L31_PosOneLeast
import Game.Levels.StructureIsomorphisms.L32_MonotoneImageLeast
import Game.Levels.StructureIsomorphisms.L33_NoMonotoneSurj
import Game.Levels.StructureIsomorphisms.L34_NoOrderBijection
import Game.Levels.StructureIsomorphisms.L35_SameSizeNotOrder
import Game.Levels.StructureIsomorphisms.L36_AddIsoRefl
import Game.Levels.StructureIsomorphisms.L37_AddIsoSymm
import Game.Levels.StructureIsomorphisms.L38_AddIsoTrans
import Game.Levels.StructureIsomorphisms.L39_IntEvenAddIso

World "StructureIsomorphisms"
Title "第27回　構造として数学を見る"
Introduction "
第18回第53問で、正の自然数全体と整数全体には全単射があると分かりました。小さいものから順に対応させることもできるでしょうか。

まず、整数を 1 だけ移す全単射で、和と大小関係がどう変わるかを調べます。次に、整数全体と偶数全体を、加法と乗法のそれぞれに注目して比べます。ある写像が条件を満たさなかったとき、別の写像ならどうかも考えてみましょう。

反例の選び方は一つとは限りません。入力例と別の組を選んでも証明できますが、その後のヒントが表示されないことがあります。
"
Conclusion "
### 全単射にどんな条件を加えるか
正の自然数には最小元があり、整数にはありません。順序を保つ全射は最小元を最小元に送るので、冒頭の二つの集合は同じ濃度でも通常の順序では同型になりません。全単射で要素を対応させた上で、どの演算や関係を保ちたいのかが大切です。

### 順序の保存と反映
`x ≤ y` から `f x ≤ f y` を導くのが保存、逆向きに導くのが反映です。整数を 1 だけ移す写像には両方が成り立ちます。第13・14問の二つの半順序では、比較できなかった二元が移った先で比較できました。定義域が全順序なら、反対向きの比較も使えるため、順序を保つ単射は必ず順序を反映します。

### 同型を作る方法と、存在を否定する方法
整数を 2 倍する写像は偶数全体への加法同型です。恒等写像・逆写像・合成を使えば、加法同型が存在するという関係の反射性・対称性・推移性が分かります。

一方、乗法を保つ全射なら 1 の像をどの偶数に掛けても、その偶数は変わらないはずです。2 に掛けてみると、その値は 1 に限られ、偶数にはなりません。単位元や最小元のように、どの候補でも保たれる性質を探すと、すべての候補を一度に退けられます。

### 比較の判定と古典的選択
第15問の `by_contra` は `LinearOrder` が与える比較の判定を使います。第15問の証明に、任意の命題を対象とする排中律は要りません。第24・25・39問で使う同型は、`Equiv.ofBijective` で逆写像を作る際に `Classical.choice` に依存します。偶数を 2 で割る規則を直接書くこともできます。第35問の濃度の一致にも、第18回の定理を通じて古典的選択が含まれます。

### 数の構成とのつながり
[第26回「整数・有理数・実数の構成」](../numberconstruction) に登場する二通りの実数の構成を比べるときも、加法・乗法・順序を一緒に保つ対応が問題になります。二つの構成が完備順序体として同型であることの証明は、ここでは扱いません。

第26回と第27回を終えると、[第28回「基本演習」](../basicexercises) に進めます。
"
