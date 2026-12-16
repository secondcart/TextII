import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 18
Title "奇数の原像を構成する"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

終域の正の奇数 y について、原像は ((y+1)/2, false) です。
"

/-- 奇数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint (strict := true) "終域の値の正値性を取ります。途中で使う `0 < ↑{y}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := {y}.property`"
  have hy := y.property
  Hint (strict := true) "奇数の原像の第一成分が正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < ({y}.val + 1) / 2 := by omega`"
  have hp : 0 < (y.val + 1) / 2 := by omega
  Hint (strict := true) "奇数の原像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(⟨({y}.val + 1) / 2, {hp}⟩, false), ?_⟩`"
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  Hint (strict := true) "部分型の値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "奇数の場合の式を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * (({y}.val + 1) / 2) - 1 = {y}.val`"
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  Hint (strict := true) "割り算と余りの関係を使います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.parityEvenPreimage

Conclusion "
### 証明を振り返る
正の奇数 y に 1 を足して半分にすると正の自然数になります。この番号と false の組を写せば、2 倍してから 1 を引くので y に戻ります。
"
