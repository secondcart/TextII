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
冪集合の元は集合、直積の元は順序対です。一般の集合は `Set`、有限集合は `Finset` を使います。第1〜6問で冪集合、第7〜10問で有限集合の数え方、第11〜14問で順序対、第15〜20問で直積、第21〜29問で章末演習を学びます。Typewriterで一行ずつ証明します。
"
Conclusion "
### 冪集合と包含
冪集合の元は元の集合の部分集合です。有限集合でも `Finset.mem_powerset` によって所属を包含に直せます。空集合の冪集合は空ではなく空集合を唯一の元として持ちます。

### 順序対と直積
順序対の等号は成分ごとの等号です。直積への所属は各成分の所属の連言です。集合の順番を変えるなら順序対の成分も入れ替えます。

### 有限集合の数え上げ
n 元集合の冪集合は 2ⁿ 個、m 元集合と n 元集合の直積は m × n 個です。第28問では二つの公式を組み合わせました。元を知らなくても要素数から数えられます。

### 証明と論理
この回のゲーム内の証明では排中律を使う場合分けや背理法は必要ありませんでした。与えられた選言の分解や、実際の等号・所属の証明から推論しました。ただし数え上げの一般公式は Mathlib から利用しており、その内部の公理への依存まで主張しているわけではありません。次は関係と写像のどちらからでも学べます。
"
