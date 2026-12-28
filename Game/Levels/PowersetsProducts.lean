import Game.Levels.PowersetsProducts.L01_PowersetDef
import Game.Levels.PowersetsProducts.L02_EmptyMemPowerset
import Game.Levels.PowersetsProducts.L03_SelfMemPowerset
import Game.Levels.PowersetsProducts.L04_SingletonMemPowerset
import Game.Levels.PowersetsProducts.L05_EmptyPowerset
import Game.Levels.PowersetsProducts.L06_PowersetMono
import Game.Levels.PowersetsProducts.L07_FinsetCard
import Game.Levels.PowersetsProducts.L08_TwoPowerset
import Game.Levels.PowersetsProducts.L09_TwoCard
import Game.Levels.PowersetsProducts.L10_PowersetCard
import Game.Levels.PowersetsProducts.L11_PairProjections
import Game.Levels.PowersetsProducts.L12_PairEq
import Game.Levels.PowersetsProducts.L13_PairOrder
import Game.Levels.PowersetsProducts.L14_Kuratowski
import Game.Levels.PowersetsProducts.L15_ProductDef
import Game.Levels.PowersetsProducts.L16_ProductIntro
import Game.Levels.PowersetsProducts.L17_ProductElim
import Game.Levels.PowersetsProducts.L18_ProductExists
import Game.Levels.PowersetsProducts.L19_ProductOrder
import Game.Levels.PowersetsProducts.L20_ProductCard
import Game.Levels.PowersetsProducts.L21_LettersPowerset
import Game.Levels.PowersetsProducts.L22_LettersCard
import Game.Levels.PowersetsProducts.L23_GenericTripleCard
import Game.Levels.PowersetsProducts.L24_ExerciseAB
import Game.Levels.PowersetsProducts.L25_ExerciseBA
import Game.Levels.PowersetsProducts.L26_ExerciseProductCard
import Game.Levels.PowersetsProducts.L27_ExerciseBPowerset
import Game.Levels.PowersetsProducts.L28_ExerciseBCard
import Game.Levels.PowersetsProducts.L29_ProductEmpty

World "PowersetsProducts"
Title "第9回　冪集合と直積"
Introduction "
空集合の冪集合には、元がいくつあるでしょうか。空集合と別の集合との直積ではどうでしょうか。

冪集合の元は部分集合、直積の元は順序対です。第6回の `∈` と `⊆` の違いを思い出して、それぞれの元に何を選べるか考えます。

一般の集合には `Set`、要素数を計算する有限集合には `Finset` を使います。小さな例を紙に書き出してから、元の数だけが分かっている場合にも使える公式を確かめましょう。

第9・14・25・29問には、クリア後に紙で考える課題があります。[第9回の解説](https://github.com/secondcart/TextII/blob/main/docs/world09.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 冪集合と包含
冪集合の元は元の集合の部分集合です。有限集合でも `Finset.mem_powerset` によって所属を包含に直せます。空集合にも部分集合が一つあります。空集合自身です。したがって空集合の冪集合は一点集合です。

### 順序対と直積
順序対の等号は成分ごとの等号です。直積への所属は各成分の所属の連言です。一方が空集合なら、その成分を選べないため直積は空です。集合の順番を変えるなら順序対の成分も入れ替えます。

### 有限集合の数え上げ
n 元集合の冪集合は 2ⁿ 個、m 元集合と n 元集合の直積は m × n 個です。第28問では二つの公式を組み合わせました。元を知らなくても要素数から数えられます。

### 証明と論理
この回のゲーム内の証明では排中律を使う場合分けや背理法は必要ありませんでした。与えられた選言の分解や、実際の等号・所属の証明から推論しました。ただし数え上げの一般公式は Mathlib から利用しており、その内部の公理への依存まで主張しているわけではありません。

### 次に学べる二つの回

順序対の集合で「どの二つの元が関係するか」を表すのが[第10回「二項関係」](../relations) です。「一つの入力に出力がただ一つ」という条件に注目するのが[第13回「写像」](../maps) です。どちらからでも始められます。
"
