import Game.Levels.CantorTheorem.L01_PowersetMem
import Game.Levels.CantorTheorem.L02_SelfInPowerset
import Game.Levels.CantorTheorem.L03_MemDiagonal
import Game.Levels.CantorTheorem.L04_NegOfIff
import Game.Levels.CantorTheorem.L05_NotIffNot
import Game.Levels.CantorTheorem.L06_DiagonalNe
import Game.Levels.CantorTheorem.L07_MissingRange
import Game.Levels.CantorTheorem.L08_NoSurj
import Game.Levels.CantorTheorem.L09_SingletonMem
import Game.Levels.CantorTheorem.L10_SingletonInj
import Game.Levels.CantorTheorem.L11_SizeLE
import Game.Levels.CantorTheorem.L12_NoEquiv
import Game.Levels.CantorTheorem.L13_Strict
import Game.Levels.CantorTheorem.L14_EmptyPowerNonempty
import Game.Levels.CantorTheorem.L15_EmptyPowerUnique
import Game.Levels.CantorTheorem.L16_EmptyStrict
import Game.Levels.CantorTheorem.L17_ThreeDiagonal
import Game.Levels.CantorTheorem.L18_ThreeNoHit
import Game.Levels.CantorTheorem.L19_PowerAgain
import Game.Levels.CantorTheorem.L20_PowerHierarchy
import Game.Levels.CantorTheorem.L21_NoGreatestSize
import Game.Levels.CantorTheorem.L22_BoolSingletonInj
import Game.Levels.CantorTheorem.L23_BoolNoEquivByCantor
import Game.Levels.CantorTheorem.L24_TwoCard
import Game.Levels.CantorTheorem.L25_TwoPowerCard
import Game.Levels.CantorTheorem.L26_BoolNoEquivByCard
import Game.Levels.CantorTheorem.L27_BoolDiagonal
import Game.Levels.CantorTheorem.L28_BoolDiagonalNeBoth
import Game.Levels.CantorTheorem.L29_DecodeOutside
import Game.Levels.CantorTheorem.L30_DecodeEncode
import Game.Levels.CantorTheorem.L31_DecodeSurj
import Game.Levels.CantorTheorem.L32_NoReverseInj
import Game.Levels.CantorTheorem.L33_NoReverseEmbedding

World "CantorTheorem"
Title "第21回　Cantorの定理"
Introduction "
どんな集合でも、その元を一つずつ行番号に使えば、すべての部分集合を表に書き出せるでしょうか。

`f : α → Set α` を一つの表と見ます。行 `a` には部分集合 `f a` が書いてあり、列 `x` を見ると `x ∈ f a` かどうかが分かります。行と列に同じ型を使っていることが、表にない集合を作る鍵です。

第18回の濃度の比較から始められます。第20回で二値列を学んだ方は、行番号が自然数でなくても対角線論法が働く理由を考えてみてください。
"
Conclusion "
### どの表からも漏れる集合

任意の `f : α → Set α` に対し、対角集合を `D = {a | a ∉ f a}` と置きます。第 `a` 行とは列 `a` で所属が逆になります。もし `f a = D` なら `a ∈ D ↔ a ∉ D` となるので、`D` を出力する行はありません。どんな表を作っても、部分集合をすべて書き出すことはできません。

### 一点集合と空の型

`a ↦ {a}` は単射です。冪集合への全射は存在しないので全単射もなく、`TextII.SizeLT α (Set α)` が成り立ちます。これが Cantor の定理です。`Empty` には元がなくても、`Set Empty` には空集合が一つあります。ここでも濃度は 0 から 1 に増えます。

### 濃度に最大はあるか

`α` から `Set α`、さらに `Set (Set α)` へと進むたびに濃度は真に増えます。いずれも同じ宇宙レベルの型です。どの型を最大の候補にしても、そのレベルにもっと大きい濃度の型があります。

### 矢印を逆にすると

`i : Set α → α` が単射なら、`i S` を `S` に戻す復号写像を作れます。これは `α` から `Set α` への全射になるため、第8問と矛盾します。したがって逆向きの単射はありません。

### 排中律と選択を使ったところ

第4〜8問では、同値の二つの向きを順に使うだけで矛盾に達します。排中律も選択公理も要りません。第29〜33問の復号写像では、原像があるかを排中律で分け、あるときは `Classical.choose` で一つ選びます。第33問の紙の課題のように、原像の存在をそのまま所属条件に書けば、どちらも使わずに単射を否定できます。

次の[第22回「素朴な集合論の限界」](../naivesettheory) では、Russell の逆理を通して、条件を満たすものをどんな範囲から集められるかを考えます。
"
