import Game.Levels.NaiveSetTheory.L01_MemRestrict
import Game.Levels.NaiveSetTheory.L02_RestrictSubset
import Game.Levels.NaiveSetTheory.L03_RestrictIntro
import Game.Levels.NaiveSetTheory.L04_SmallPositive
import Game.Levels.NaiveSetTheory.L05_SmallNegative
import Game.Levels.NaiveSetTheory.L06_SmallOutside
import Game.Levels.NaiveSetTheory.L07_TypedComprehension
import Game.Levels.NaiveSetTheory.L08_GraphMem
import Game.Levels.NaiveSetTheory.L09_GraphPower
import Game.Levels.NaiveSetTheory.L10_RussellSelf
import Game.Levels.NaiveSetTheory.L11_RussellContradiction
import Game.Levels.NaiveSetTheory.L12_NoRussell
import Game.Levels.NaiveSetTheory.L13_UnrestrictedRussell
import Game.Levels.NaiveSetTheory.L14_UnrestrictedImpossible
import Game.Levels.NaiveSetTheory.L15_UnrestrictedUniversal
import Game.Levels.NaiveSetTheory.L16_BoundedMem
import Game.Levels.NaiveSetTheory.L17_BoundedSubset
import Game.Levels.NaiveSetTheory.L18_BoundedNoSelf
import Game.Levels.NaiveSetTheory.L19_BoundedIff
import Game.Levels.NaiveSetTheory.L20_BoundedNotMem
import Game.Levels.NaiveSetTheory.L21_BoundedBoth
import Game.Levels.NaiveSetTheory.L22_ToyMembership
import Game.Levels.NaiveSetTheory.L23_ToyNoSelf
import Game.Levels.NaiveSetTheory.L24_ToyBounded
import Game.Levels.NaiveSetTheory.L25_ToyBoth
import Game.Levels.NaiveSetTheory.L26_NoUniversal
import Game.Levels.NaiveSetTheory.L27_RussellDirect

World "NaiveSetTheory"
Title "第22回　素朴な集合論の限界"
Introduction "
どんな条件でも、それを満たすものをすべて集めて、一つの集合にできるでしょうか。

「自分自身に属さない」という条件で試してみます。第21回で、表の行番号と同じ位置の所属を反転したことを思い出してください。今回は、所属を調べる範囲を先に決めると、同じ議論の結論がどう変わるかを追います。

まず整数と写像のグラフで範囲を確かめます。次に、`E x y` を「`x` は `y` の元」と読むことにして、条件を書くことと、その条件を満たす対象が存在することを区別します。
"
Conclusion "
### 集める範囲はどこか

`{x | x ∈ A ∧ P x}` では、すでにある `A` の元を条件 `P` で絞ります。`{x : ℤ | 0 ≤ x}` でも、型によって候補は整数に限られます。`Set.univ : Set α` は型 `α` の全体集合です。

### Russell の逆理と無制限な内包

任意の条件に対して、その条件を満たすものをすべて元に持つ対象が存在すると仮定します。「自分自身に属さない」を選び、得られた対象 `R` 自身を代入すると、`R ∈ R ↔ R ∉ R` となって矛盾します。したがって、条件を書けるだけでそのような対象の存在を認めることはできません。

### 範囲を限ると何が変わるか

`A` の中に限ると、`R ∈ R ↔ (R ∈ A ∧ R ∉ R)` です。矛盾を導くには `R ∈ A` という追加の仮定が要ります。こうして `R(A) ∉ A` が分かります。`R(A) ⊆ A` は各元についての主張なので、両立します。二対象の例では `R(A) = A` でも両立しました。

### 普遍集合があったら

どの `A` に対してもこの絞り込みができるとします。すべての対象を含む普遍集合 `V` があれば、`R(V)` も `V` に属するはずです。これは第20問に反します。ここで使った存在の仮定は、第26問の `hSep` です。

### 排中律を使ったか

第10〜12問、第18〜20問、第27問では、第21回第4・5問と同様に、自己所属を仮定して否定を得ます。逆方向を使えるときは、その否定から自己所属を取り戻せます。排中律で真偽を先に決める必要はありません。第23問の `cases` は、型 `Bool` の二つの値を調べています。

次の[第23回「ZFCの公理を眺める」](../zfcaxioms) では、どの公理がどんな集合の存在を保証するのかを確かめます。
"
