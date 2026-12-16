import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 26
Title "要素数による全単射の不存在"

Introduction "
二元集合を Bool で表します。false と true の二つを、それぞれ含めるかどうかで部分集合を区別できます。

ここではCantorの定理を使わず、有限集合の要素数を比較して同じ結論を得ます。
"

/-- 要素数による全単射の不存在。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "全単射なら両側の有限型の要素数は等しくなります。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := Fintype.card_congr {e}`"
  have heq := Fintype.card_congr e
  Hint (strict := true) "Bool の要素数は2です。途中で使う `Fintype.card Bool = 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 := TextII.cantorTwoCard`"
  have h2 := TextII.cantorTwoCard
  Hint (strict := true) "Set Bool の要素数は4です。途中で使う `Fintype.card (Set Bool) = 4` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h4 := TextII.cantorTwoPowerCard`"
  have h4 := TextII.cantorTwoPowerCard
  Hint (strict := true) "2と4が等しいという矛盾を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.cantorTwoPowerCard TextII.cantorExerciseCard

Conclusion "
### 紙の証明
Bool の元は二つである。各元を入れるかどうかの選択が独立に二通りあるので、冪集合には四つの元がある。有限な二集合の要素数が異なるから全単射は存在しない。
"
