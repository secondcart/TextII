import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 45
Title "総仕上げ：自然数の後続写像は全射でない"

Introduction "自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。"

/-- 総仕上げ：自然数の後続写像は全射でない。 -/
Statement : ¬ Function.Surjective Nat.succ := by
  Hint "全射と仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "0に到達する入力を取り出します。"
  Hint (hidden := true) "入力例：`rcases h 0 with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases h 0 with ⟨a, ha⟩
  Hint "後続が0になることはありません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.succInjective

NewTheorem TextII.succNotSurjective

Conclusion "有限性という仮定の重要性が分かりました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射と仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 0に到達する入力を取り出します。 Lean：`rcases h 0 with ⟨a, ha⟩`\n3. 整数・自然数の線形算術を確認する。 後続が0になることはありません。 Lean：`omega`"
