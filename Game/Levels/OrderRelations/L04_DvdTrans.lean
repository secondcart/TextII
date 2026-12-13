import Game.Topics.OrderRelations

World "OrderRelations"
Level 4
Title "正の自然数の整除：推移性"

Introduction "第10回の整除の推移性と同じ構造です。"

/-- 正の自然数の整除：推移性。表示された命題を証明してください。 -/
Statement : TextII.RelTrans TextII.dvdOrder := by
  Hint "三元と二つの整除条件を導入します。"
  intro a b c hab hbc
  Hint "第一の整除条件を展開します。"
  change a.val ∣ b.val at hab
  Hint "第二の整除条件を展開します。"
  change b.val ∣ c.val at hbc
  Hint "結論も自然数の整除です。"
  change a.val ∣ c.val
  Hint "b の値が a の値の k 倍と分かります。"
  rcases hab with ⟨k, hk⟩
  Hint "c の値が b の値の l 倍と分かります。"
  rcases hbc with ⟨l, hl⟩
  Hint "新たな証人を k と l の積にします。"
  refine ⟨k * l, ?_⟩
  Hint "二つの等式を順に代入します。"
  rw [hl, hk]
  Hint "積の結合律に相当する等式を示します。"
  ring

NewTheorem TextII.dvdOrderAnti

Conclusion "証人の積を構成すればよいことを再確認しました。"
