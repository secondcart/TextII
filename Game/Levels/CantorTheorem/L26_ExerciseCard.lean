import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 26
Title "演習21.2(1)-C：要素数による全単射の不存在"

Introduction "ここではCantorの定理を使わず、有限集合の要素数を比較して同じ結論を得ます。"

/-- 演習21.2(1)-C：要素数による全単射の不存在。 -/
Statement : ¬ Nonempty (Bool ≃ Set Bool) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint (strict := true) "全単射なら両側の有限型の要素数は等しくなります。"
  Hint (hidden := true) "入力例：`have heq := Fintype.card_congr e`。変数名は画面に合わせてください。"
  have heq := Fintype.card_congr e
  Hint (strict := true) "Bool の要素数は2です。"
  Hint (hidden := true) "入力例：`have h2 := TextII.cantorTwoCard`。変数名は画面に合わせてください。"
  have h2 := TextII.cantorTwoCard
  Hint (strict := true) "Set Bool の要素数は4です。"
  Hint (hidden := true) "入力例：`have h4 := TextII.cantorTwoPowerCard`。変数名は画面に合わせてください。"
  have h4 := TextII.cantorTwoPowerCard
  Hint "2と4が等しいという矛盾を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.cantorTwoPowerCard TextII.cantorExerciseCard

Conclusion "演習21.2(1)-C：要素数による全単射の不存在を確認しました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 後で利用する中間結果を証明する。 全単射なら両側の有限型の要素数は等しくなります。 Lean：`have heq := Fintype.card_congr e`\n4. 後で利用する中間結果を証明する。 Bool の要素数は2です。 Lean：`have h2 := TextII.cantorTwoCard`\n5. 後で利用する中間結果を証明する。 Set Bool の要素数は4です。 Lean：`have h4 := TextII.cantorTwoPowerCard`\n6. 整数・自然数の線形算術を確認する。 2と4が等しいという矛盾を導きます。 Lean：`omega`"
