import Game.Topics.Relations

World "Relations"
Level 14
Title "自然数の順序：反対称性"

Introduction "
a ≤ b と b ≤ a が同時に成立すれば a = b です。

式を整理して `∀ (a b : ℕ), TextII.leRel a b → TextII.leRel b a → a = b` という形で考えてみましょう。
"

/-- 自然数の順序：反対称性。 -/
Statement : TextII.RelAntisymm TextII.leRel := by
  Hint "反対称性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelAntisymm`"
  unfold TextII.RelAntisymm
  Hint "双方向の関係を仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint "不等号の反対称性を表す定理を使います。"
  Hint (hidden := true) "入力例　`exact le_antisymm {hab} {hba}`"
  exact le_antisymm hab hba

NewTheorem le_antisymm

Conclusion "
### 証明を振り返る
a ≤ b と b ≤ a が同時に成り立つと、どちらも相手より大きくはなれません。したがって a = b です。
"
