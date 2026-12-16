import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 42
Title "符号付き分数写像は全射"

Introduction "符号付き分数写像は全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 符号付き分数写像は全射。 -/
Statement : Function.Surjective TextII.fraction := by
  Hint "任意の有理数を取ります。"
  Hint (hidden := true) "入力例：`intro r`。変数名は画面に合わせてください。"
  intro r
  Hint "分子と正の分母を証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩
  Hint "分数表示を復元します。"
  Hint (hidden := true) "入力例：`exact Rat.num_div_den r`。変数名は画面に合わせてください。"
  exact Rat.num_div_den r

NewDefinition TextII.fraction
NewTheorem TextII.positiveRationalsCountable

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の有理数を取ります。 Lean：`intro r`\n2. 現在のゴールに対応する証明操作を行う。 分子と正の分母を証人として選びます。 Lean：`refine ⟨(r.num, ⟨r.den, r.den_pos⟩), ?_⟩`\n3. 得られた証明を現在の結論に適用する。 分数表示を復元します。 Lean：`exact Rat.num_div_den r`"
