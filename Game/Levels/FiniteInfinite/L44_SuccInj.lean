import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 44
Title "補充：自然数の後続写像は単射"

Introduction "無限集合で有限集合の性質が失敗する例を扱います。Nat.succ n は n+1 です。"

/-- 補充：自然数の後続写像は単射。 -/
Statement : Function.Injective Nat.succ := by
  Hint "入力と出力の等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "後続の等号から元の自然数の等号を導きます。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "自然数の後続写像は単射です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 入力と出力の等号を導入します。 Lean：`intro a b hab`\n2. 整数・自然数の線形算術を確認する。 後続の等号から元の自然数の等号を導きます。 Lean：`omega`"
