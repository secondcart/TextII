import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 16
Title "演習28.6-C：単射性"

Introduction "congrArg は部分型の値を比較し、Subtype.ext は値の等号から部分型の等号を作ります。"

/-- 演習28.6-C：単射性。 -/
Statement : Function.Injective TextII.parityMap := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro p q h`。変数名は画面に合わせてください。"
  intro p q h
  Hint (strict := true) "出力の部分型から自然数の値の等号を得ます。"
  Hint (hidden := true) "入力例：`have hv := congrArg (fun k : TextII.PosNat => k.val) h`。変数名は画面に合わせてください。"
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv`。変数名は画面に合わせてください。"
  change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv
  Hint (strict := true) "算術的な補助定理を使います。"
  Hint (hidden := true) "入力例：`have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv`。変数名は画面に合わせてください。"
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  Hint "部分型の等号とビットの等号から順序対の等号を作ります。"
  Hint (hidden := true) "入力例：`exact Prod.ext (Subtype.ext he.1) he.2`。変数名は画面に合わせてください。"
  exact Prod.ext (Subtype.ext he.1) he.2

NewTheorem TextII.parityValueInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro p q h`\n2. 後で利用する中間結果を証明する。 出力の部分型から自然数の値の等号を得ます。 Lean：`have hv := congrArg (fun k : TextII.PosNat => k.val) h`\n3. 定義上等しい具体的な式に読み替える。 写像の定義を展開します。 Lean：`change TextII.parityValue p.1.val p.2 = TextII.parityValue q.1.val q.2 at hv`\n4. 後で利用する中間結果を証明する。 算術的な補助定理を使います。 Lean：`have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv`\n5. 得られた証明を現在の結論に適用する。 部分型の等号とビットの等号から順序対の等号を作ります。 Lean：`exact Prod.ext (Subtype.ext he.1) he.2`"
