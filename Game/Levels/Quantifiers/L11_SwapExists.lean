import Game.Topics.Quantifiers

World "Quantifiers"
Level 11
Title "存在量化どうしの交換"

Introduction "
二つの証人が存在するとき、順番を変えて同じ証人を選ぶことができます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 存在量化どうしの交換。 -/
Statement {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  Hint (strict := true) "二つの証人を選ぶ順序を、どちら向きにも交換できることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず x、次に y が存在するという仮定を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二重の存在から、両方の証人と P x y の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, y, hp⟩`"
  rcases h with ⟨x, y, hp⟩
  Hint (strict := true) "証人を y、x の順に詰め直します。P の引数の順は変わりません。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{y}, {x}, {hp}⟩`"
  exact ⟨y, x, hp⟩
  Hint (strict := true) "逆に y、x の順で証人があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "外側の y、内側の x、最後に条件の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨y, x, hp⟩`"
  rcases h with ⟨y, x, hp⟩
  Hint (strict := true) "今度は x を外側に、y を内側に置き、同じ条件の証明を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{x}, {y}, {hp}⟩`"
  exact ⟨x, y, hp⟩

Conclusion "
### 証明を振り返る
条件を満たす x と y があれば、最初に y を示してから x を示しても、同じ組に関する P x y が成り立ちます。逆向きも証人の提示順を入れ替えるだけです。
"
