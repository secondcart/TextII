import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 26
Title "要素数で Bool と冪集合の全単射を否定する"

Introduction "
第24・25問で求めた二つの個数は、もし全単射があればどんな関係になるでしょうか。

第23問と同じ主張を、第17回で使った `Fintype.card_congr` から導きます。
"

/-- 要素数で Bool と冪集合の全単射を否定する。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint "要素数の等式を引き出せるように、全単射の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{h} から全単射を一つ取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "第17回の定理で {e} の定義域と終域の要素数を比べ、等式に名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint (strict := true) "等式の左辺を評価できるように、第24問の結果を手元に置きます。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 := TextII.cantorTwoCard`"
  have h2 := TextII.cantorTwoCard
  Hint (strict := true) "右辺に対応するのは、第25問で数えた部分集合の個数です。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 := TextII.cantorTwoPowerCard`"
  have h4 := TextII.cantorTwoPowerCard
  Hint "三つの等式は自然数についての主張です。両立しないことを算術で確かめます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.cantorTwoPowerCard

Conclusion "
### 紙の証明
`Bool` と `Set Bool` の間に全単射があれば、二つの有限型の要素数は等しくなります。しかし一方は 2 個、他方は 4 個です。したがって全単射はありません。第23問は無限の型でも使える対角線論法、今回は有限な二つの型の数え上げを使いました。
"
