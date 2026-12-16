import Game.Topics.Quantifiers

World "Quantifiers"
Level 19
Title "型全体での全称量化の否定"

Introduction "
章末演習の準備です。第12問の所属条件がない場合を証明します。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 型全体での全称量化の否定。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∀ x : α, P x)) ↔ (∃ x : α, ¬ P x) := by
  Hint (strict := true) "反例を探す向きと、反例から全称命題を否定する向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "P はすべての元で成り立つわけではないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "反例の存在を背理法で示すため、反例は一つもないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hnone`"
  by_contra hnone
  Hint (strict := true) "最初の仮定に反するよう、すべての元について P を示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "特定の性質に頼らず、任意の元を一つ取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "この元で P が成立しないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hx`"
  by_contra hx
  Hint (strict := true) "選んだ元と P の否定を組にすれば、存在しないはずの反例ができました。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hnone} ⟨{x}, {hx}⟩`"
  exact hnone ⟨x, hx⟩
  Hint (strict := true) "逆方向では反例があるのにすべての元で P が成り立つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hall`"
  intro h hall
  Hint (strict := true) "P が成立しない具体的な元を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx⟩`"
  rcases h with ⟨x, hx⟩
  Hint (strict := true) "全称命題をその元に適用すれば、P の証明と否定がそろいます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx} ({hall} {x})`"
  exact hx (hall x)

Conclusion "
### 紙の証明
反例が存在すれば、全称命題をその反例に適用して矛盾を得ます。逆に反例がないと仮定すれば、どの対象についても条件を否定できず、古典論理により全称命題が成り立ちます。
"
