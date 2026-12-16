import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 17
Title "偶数の原像を構成する"

Introduction "
正の自然数 n とビットの組に、2n−1 か 2n という連続した二つの番号を割り当てます。出力の偶奇を見ればどちらの式を使ったか分かります。

終域の正の偶数 y について、原像は (y/2, true) です。
"

/-- 偶数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint (strict := true) "終域の値の正値性を取ります。途中で使う `0 < ↑{y}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := {y}.property`"
  have hy := y.property
  Hint (strict := true) "偶数なので半分も正です。途中で使う `0 < ↑{y} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {y}.val / 2 := by omega`"
  have hp : 0 < y.val / 2 := by omega
  Hint (strict := true) "偶数の原像を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨(⟨{y}.val / 2, {hp}⟩, true), ?_⟩`"
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  Hint (strict := true) "部分型の値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "偶数の場合の式を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * ({y}.val / 2) = {y}.val`"
  change 2 * (y.val / 2) = y.val
  Hint (strict := true) "割り算と余りの関係を使います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.parityInj

Conclusion "
### 証明を振り返る
正の偶数 y の半分は再び正の自然数です。これを番号にし、偶数側の true を選べば 2 倍されて y に戻ります。
"
