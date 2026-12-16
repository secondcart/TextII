import Game.Topics.Relations

World "Relations"
Level 11
Title "等号の推移性"

Introduction "RelTrans R は R a b と R b c から R a c を導けることです。等号の場合は a=b, b=c をつなぎます。hab.trans hbc や calc でも書けますが、ゲームでは既習の rw を使います。"

/-- 等号の推移性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.RelTrans`。変数名は画面に合わせてください。"
  unfold TextII.RelTrans
  Hint "三つの対象と二つの等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b c hab hbc`。変数名は画面に合わせてください。"
  intro a b c hab hbc
  Hint "a を b に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hab]`。変数名は画面に合わせてください。"
  rw [hab]
  Hint "残った b = c は仮定 hbc です。"
  Hint (hidden := true) "入力例：`exact hbc`。変数名は画面に合わせてください。"
  exact hbc

NewDefinition TextII.RelTrans

Conclusion "推移性は二つの関係をつなぐ性質です。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 推移性の定義を展開します。 Lean：`unfold TextII.RelTrans`\n2. 仮定を置くか、任意の対象を固定する。 三つの対象と二つの等号を導入します。 Lean：`intro a b c hab hbc`\n3. 等式または同値を用いて書き換える。 a を b に書き換えます。 Lean：`rw [hab]`\n4. 得られた証明を現在の結論に適用する。 残った b = c は仮定 hbc です。 Lean：`exact hbc`"
