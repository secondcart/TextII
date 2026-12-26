import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 30
Title "三進級数による写像は単射"

Introduction "
第29問で一つずつ確かめた成分の等号を、二列そのものの等号にまとめるにはどの道具を使いますか。

第6問で列の等号から一成分の等号を取り出した操作と、向きを比べてください。
"

/-- 三進級数による写像は単射。 -/
Statement : Function.Injective TextII.ternary := by
  Hint "二つの列の三進級数の値が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "列の等号を任意の成分の等号に帰着します。"
  Hint (hidden := true) "入力例　`funext n`"
  funext n
  Hint "数学的帰納法で証明した成分の一致を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.digitEq {n} {a} {b} {h}`"
  exact TextII.digitEq n a b h

NewTheorem TextII.digitEq

Conclusion "
### 証明を振り返る
等しい実数値から任意の位置の成分が一致すると分かります。二値列は自然数からの関数なので、関数の外延性により二列は等しくなります。これで三進級数による写像の単射性が示せました。

### 紙で考える課題
先頭が 1 の二値列 1, 0, 1, 0, … を三進級数に送り、等比級数の和を求めてください。次に二進小数の 0.1000… と 0.0111… を比べましょう。二進展開では単射にならない理由と、三進展開で 0 と 2 だけを使う効果を説明できますか。
"
