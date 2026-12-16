import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 37
Title "空集合には自然数からの写像がない"

Introduction "空集合には自然数からの写像がない。各段階で仮定とゴールの対応を確認しましょう。"

/-- 空集合には自然数からの写像がない。 -/
Statement : ¬ Nonempty (ℕ → Fin 0) := by
  Hint "写像が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "写像を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "0の出力は存在しない型の元になり矛盾します。"
  Hint (hidden := true) "入力例：`exact Fin.elim0 (e 0)`。変数名は画面に合わせてください。"
  exact Fin.elim0 (e 0)

NewTheorem TextII.countableIffEnumeration

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 写像が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 写像を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 得られた証明を現在の結論に適用する。 0の出力は存在しない型の元になり矛盾します。 Lean：`exact Fin.elim0 (e 0)`"
