import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 25
Title "定理18.3：構成した写像は全射"

Introduction "g(b) が A* に属するかどうかで、二種類の証人を使い分けます。"

/-- 定理18.3：構成した写像は全射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  Hint "所属の判定に古典論理を使います。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "終域の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro b`。変数名は画面に合わせてください。"
  intro b
  Hint (strict := true) "g b の所属で分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : g b ∈ TextII.sbStar f g`。変数名は画面に合わせてください。"
  by_cases hb : g b ∈ TextII.sbStar f g
  Hint "中側の証人の存在を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbSurjInside f g hg b hb`。変数名は画面に合わせてください。"
  exact TextII.sbSurjInside f g hg b hb
  Hint "外側の証人の存在を使います。"
  Hint (hidden := true) "入力例：`exact TextII.sbSurjOutside f g hg b hb`。変数名は画面に合わせてください。"
  exact TextII.sbSurjOutside f g hg b hb

NewTheorem TextII.sbSurjOutside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 所属の判定に古典論理を使います。 Lean：`classical`\n2. 仮定を置くか、任意の対象を固定する。 終域の任意の元を取ります。 Lean：`intro b`\n3. 命題の真偽で場合分けする。 g b の所属で分けます。 Lean：`by_cases hb : g b ∈ TextII.sbStar f g`\n4. 得られた証明を現在の結論に適用する。 中側の証人の存在を使います。 Lean：`exact TextII.sbSurjInside f g hg b hb`\n5. 得られた証明を現在の結論に適用する。 外側の証人の存在を使います。 Lean：`exact TextII.sbSurjOutside f g hg b hb`"
