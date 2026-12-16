import Game.Topics.Quantifiers

World "Quantifiers"
Level 13
Title "存在量化の否定：どの元も満たさない"

Introduction "
量化記号の否定の第二式です。存在しないという仮定に、条件を満たす具体的な元を渡すと矛盾します。
"

/-- 存在量化の否定：どの元も満たさない。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  Hint (strict := true) "A に P を満たす元がいないことを、各元が P を満たさないことと言い換えます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "該当する元はいないと仮定します。A のある元で P まで成り立つとどうなるでしょうか？"
  Hint (hidden := true) (strict := true) "入力例　`intro h x hx hp`"
  intro h x hx hp
  Hint (strict := true) "その元、所属、P の証明が存在の証拠になり、最初の否定に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} ⟨{x}, {hx}, {hp}⟩`"
  exact h ⟨x, hx, hp⟩
  Hint (strict := true) "逆に、A のどの元でも P は偽だとし、P を満たす元の存在も仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h hex`"
  intro h hex
  Hint (strict := true) "存在の仮定から、問題の元と A への所属、P の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hex} with ⟨x, hx, hp⟩`"
  rcases hex with ⟨x, hx, hp⟩
  Hint (strict := true) "どの元でも P は偽という仮定をその元に適用し、得られた否定に P の証明を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {x} {hx} {hp}`"
  exact h x hx hp

Conclusion "
### 紙の証明
条件を満たす元が存在しないとします。集合内の任意の元が条件を満たすと、それ自身が証人になり矛盾します。逆にすべての元で条件が否定されるなら、存在を主張する証人は取れません。
"
