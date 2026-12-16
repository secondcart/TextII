import Game.Topics.Quantifiers

World "Quantifiers"
Level 20
Title "型全体での存在量化の否定"

Introduction "
第13問から所属条件を除いた形です。後で多重量化の否定に使います。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 型全体での存在量化の否定。 -/
Statement {α : Type*} (P : α → Prop) : (¬ (∃ x : α, P x)) ↔ (∀ x : α, ¬ P x) := by
  Hint (strict := true) "P を満たす元がないことと、どの元も P を満たさないことの両方向を示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず該当する元がないとします。一つの元を選び、それが P を満たすと仮定しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`intro h x hx`"
  intro h x hx
  Hint (strict := true) "その元自体を証人にすれば存在が示され、最初の仮定に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} ⟨{x}, {hx}⟩`"
  exact h ⟨x, hx⟩
  Hint (strict := true) "逆に、すべての元で P が偽だとし、P を満たす元があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hex`"
  intro h hex
  Hint (strict := true) "存在の仮定から、証人と P が成り立つという証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hex} with ⟨x, hx⟩`"
  rcases hex with ⟨x, hx⟩
  Hint (strict := true) "全称命題が与えるのは、まさにこの証人での P の否定です。両者を組み合わせます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x} {hx}`"
  exact h x hx

Conclusion "
### 紙の証明
条件を満たす対象が存在しなければ、どの対象についてもその条件は偽です。逆に、すべての対象について条件が偽なら、条件を満たす証人が存在するという仮定から矛盾が得られます。
"
