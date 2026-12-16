import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 12
Title "商写像は常に全射"

Introduction "Quotient.inductionOn は商型の元についての命題を、すべての代表元についての命題に帰着します。自然数の帰納法ではありません。"

/-- 商写像は常に全射。 -/
Statement {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  Hint "商型の任意の元 q を取ります。"
  Hint (hidden := true) "入力例：`intro q`。変数名は画面に合わせてください。"
  intro q
  Hint "現在のゴールに対応する証明操作を行う。"
  Hint (hidden := true) "`refine Quotient.inductionOn q ?_` で代表元から作られる場合に帰着します。"
  refine Quotient.inductionOn q ?_
  Hint "任意の代表元 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "a 自身を証人とします。"
  Hint (hidden := true) "入力例：`exact ⟨a, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨a, rfl⟩

NewTheorem Quotient.inductionOn

Conclusion "任意の商型の元には代表元が存在します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 商型の任意の元 q を取ります。 Lean：`intro q`\n2. 現在のゴールに対応する証明操作を行う。 Lean：`refine Quotient.inductionOn q ?_`\n3. 仮定を置くか、任意の対象を固定する。 任意の代表元 a を取ります。 Lean：`intro a`\n4. 得られた証明を現在の結論に適用する。 a 自身を証人とします。 Lean：`exact ⟨a, rfl⟩`"
