import Game.Topics.Relations

World "Relations"
Level 10
Title "等号の反対称性"

Introduction "
RelAntisymm R は R a b と R b a の両方が成立するなら a = b となることです。対称性の否定ではありません。
"

/-- 等号の反対称性。 -/
Statement {α : Type*} : TextII.RelAntisymm (fun a b : α => a = b) := by
  Hint (strict := true) "反対称性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelAntisymm`"
  unfold TextII.RelAntisymm
  Hint (strict := true) "二つの対象と双方向の関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab hba`"
  intro a b hab hba
  Hint (strict := true) "{hab} がそのまま {a} = {b} の証明です。すべての仮定を使う必要はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hab}`"
  exact hab

NewDefinition TextII.RelAntisymm

Conclusion "
### 証明を振り返る
等号の場合、反対称性の仮定の一方がすでに a = b です。等号は対称性と反対称性を両方満たす例です。
"
