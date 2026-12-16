import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 2
Title "Fin 0 に元は存在しない"

Introduction "Nonempty は対象が少なくとも一つ存在するという命題です。Fin 0 の元が存在すると矛盾します。"

/-- Fin 0 に元は存在しない。 -/
Statement : ¬ Nonempty (Fin 0) := by
  Hint "元が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "存在する元 i を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨i⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨i⟩
  Hint (strict := true) "i の範囲条件を取り出します。"
  Hint (hidden := true) "入力例：`have hi : i.val < 0 := i.isLt`。変数名は画面に合わせてください。"
  have hi : i.val < 0 := i.isLt
  Hint "自然数が0未満になることはありません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "Fin.elim0 i でも空型から任意の結論を得られます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 元が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 存在する元 i を取り出します。 Lean：`rcases h with ⟨i⟩`\n3. 後で利用する中間結果を証明する。 i の範囲条件を取り出します。 Lean：`have hi : i.val < 0 := i.isLt`\n4. 整数・自然数の線形算術を確認する。 自然数が0未満になることはありません。 Lean：`omega`"
