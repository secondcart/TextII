import Game.Topics.Quantifiers

World "Quantifiers"
Level 13
Title "存在量化の否定：どの元も満たさない"

Introduction "
存在の否定を考えます。「合格した人が一人もいない」と「どの人も合格していない」を両方向に読み替えましょう。集合 `A` の元を一つ固定すると、何を示せばよいでしょうか。
"

/-- 存在量化の否定：どの元も満たさない。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : (¬ (∃ x ∈ A, P x)) ↔ (∀ x ∈ A, ¬ P x) := by
  Hint "A に P を満たす元がいないことを、各元が P を満たさないことと言い換えます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "該当する元はいないと仮定します。A のある元で P まで成り立つとどうなるでしょうか？"
  Hint (hidden := true) "入力例　`intro h x hx hp`"
  intro h x hx hp
  Hint "その元、所属、P の証明が存在の証拠になり、最初の否定に反します。"
  Hint (hidden := true) "入力例　`exact {h} ⟨{x}, {hx}, {hp}⟩`"
  exact h ⟨x, hx, hp⟩
  Hint "逆に、A のどの元でも P は偽だとし、P を満たす元の存在も仮定します。"
  Hint (hidden := true) "入力例　`intro h hex`"
  intro h hex
  Hint "存在の仮定から、問題の元と A への所属、P の証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hex} with ⟨x, hx, hp⟩`"
  rcases hex with ⟨x, hx, hp⟩
  Hint "どの元でも P は偽という仮定をその元に適用し、得られた否定に P の証明を渡します。"
  Hint (hidden := true) "入力例　`exact {h} {x} {hx} {hp}`"
  exact h x hx hp

Conclusion "
### 紙の証明
`A` に `P` を満たす元が存在しないとします。任意の `x ∈ A` について、もし `P x` なら `x` が証人になり、仮定に反します。よって `¬ P x` です。

逆に、どの `x ∈ A` についても `¬ P x` が成り立つとします。`P` を満たす元が存在すれば、その証人にこの全称命題を適用して矛盾します。どちらの向きも、否定したい命題を仮定して矛盾を示すだけで、排中律は使いません。
"
