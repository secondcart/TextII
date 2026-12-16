import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 30
Title "三進級数による写像は単射"

Introduction "
帰納する対象は列の成分番号です。尾部にも仮定を使えるように、「どの二列を取っても」と量化したまま帰納します。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 三進級数による写像は単射。 -/
Statement : Function.Injective TextII.ternary := by
  Hint (strict := true) "二つの列の三進級数の値が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "列の等号を任意の成分の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext n`"
  funext n
  Hint (strict := true) "数学的帰納法で証明した成分の一致を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.digitEq {n} {a} {b} {h}`"
  exact TextII.digitEq n a b h

NewTheorem TextII.digitEq

Conclusion "
### 証明を振り返る
値が等しいとき、任意の番号で二列の成分が一致すると分かりました。関数の外延性から列全体が一致し、三進符号の単射性が従います。
"
