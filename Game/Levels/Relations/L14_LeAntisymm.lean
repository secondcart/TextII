import Game.Topics.Relations

World "Relations"
Level 14
Title "自然数の順序：反対称性"

Introduction "
第13問では一方の不等式から逆向きの不等式が従うかを調べました。今度は両向きの不等式を仮定します。二つの自然数にはどんな制約が生じるでしょうか。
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
