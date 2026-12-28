import Game.Topics.Quantifiers

World "Quantifiers"
Level 11
Title "存在量化どうしの交換"

Introduction "
第10問では二つの全称量化の順番を入れ替えました。二つの存在量化でも同じことができるでしょうか。証人を取り出す順番と、条件 `P x y` に渡す引数の順番を区別しましょう。
"

/-- 存在量化どうしの交換。 -/
Statement {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  Hint "二つの証人を選ぶ順序を、どちら向きにも交換できることを示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず x、次に y が存在するという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "二重の存在から、両方の証人と P x y の証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, y, hp⟩`"
  rcases h with ⟨x, y, hp⟩
  Hint "証人を y、x の順に詰め直します。P の引数の順は変わりません。"
  Hint (hidden := true) "入力例　`exact ⟨{y}, {x}, {hp}⟩`"
  exact ⟨y, x, hp⟩
  Hint "逆に y、x の順で証人があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "外側の y、内側の x、最後に条件の証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨y, x, hp⟩`"
  rcases h with ⟨y, x, hp⟩
  Hint "今度は x を外側に、y を内側に置き、同じ条件の証明を使います。"
  Hint (hidden := true) "入力例　`exact ⟨{x}, {y}, {hp}⟩`"
  exact ⟨x, y, hp⟩

Conclusion "
### 証明を振り返る
条件を満たす x と y があれば、最初に y を示してから x を示しても、同じ組に関する P x y が成り立ちます。逆向きも証人の提示順を入れ替えるだけです。
"
