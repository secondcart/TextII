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
  intro h
  Hint "全単射 e を取り出します。"
  rcases h with ⟨e⟩
  Hint "全単射なら両側の有限型の要素数は等しくなります。"
  have heq := Fintype.card_congr e
  Hint "Bool の要素数は2です。"
  have h2 := TextII.cantorTwoCard
  Hint "Set Bool の要素数は4です。"
  have h4 := TextII.cantorTwoPowerCard
  Hint "2と4が等しいという矛盾を導きます。"
  omega

NewTheorem TextII.cantorTwoPowerCard TextII.cantorExerciseCard

Conclusion "演習21.2(1)-C：要素数による全単射の不存在を確認しました。"
