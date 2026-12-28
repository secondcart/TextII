import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 4
Title "有理数解がないことの二つの表し方"

Introduction "
「二乗して 2 になる有理数は存在しない」と「どの有理数を二乗しても 2 にはならない」はどう言い換えられますか。今回は二つの文の真偽を決めず、同値だけを証明します。
"

/-- 有理数解がないことの二つの表し方。 -/
Statement : (¬ ∃ x : ℚ, x ^ 2 = 2) ↔ (∀ x : ℚ, x ^ 2 ≠ 2) := by
  Hint "存在の否定と、候補ごとの否定を行き来します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "解が存在しないとし、任意の候補が解だと仮定します。"
  Hint (hidden := true) "入力例　`intro h x hx`"
  intro h x hx
  Hint "候補と等式を組にして存在の否定に渡します。"
  Hint (hidden := true) "入力例　`exact {h} ⟨{x}, {hx}⟩`"
  exact h ⟨x, hx⟩
  Hint "逆に、どの候補も解ではないとし、解の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h he`"
  intro h he
  Hint "存在の証明から有理数とその満たす等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {he} with ⟨x, hx⟩`"
  rcases he with ⟨x, hx⟩
  Hint "すべての候補を排除する仮定を、今取り出した数に使います。"
  Hint (hidden := true) "入力例　`exact {h} {x} {hx}`"
  exact h x hx

NewTheorem TextII.reviewSmallerPositive

Conclusion "
### 紙の証明
解が存在しないなら、どんな有理数 `x` でも `x ^ 2 = 2` とすると、その `x` が解になって矛盾します。逆にどの有理数も解でないなら、解の存在から候補を一つ取り出すだけで矛盾します。この言い換えに排中律は要りません。
"
