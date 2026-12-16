import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 13
Title "命題17.2：帰納法の基底段階"

Introduction "Fin 0 と Fin n の全単射があれば n = 0 です。n=0 と後続の場合に分けます。"

/-- 命題17.2：帰納法の基底段階。 -/
Statement : ∀ n : ℕ, (Fin 0 ≃ Fin n) → 0 = n := by
  Hint "n と全単射 e を導入します。"
  Hint (hidden := true) "入力例：`intro n e`。変数名は画面に合わせてください。"
  intro n e
  Hint "n が0か後続かに場合分けします。"
  Hint (hidden := true) "入力例：`cases n`。変数名は画面に合わせてください。"
  cases n
  Hint "n=0 の場合は反射律です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "後続の Fin は0を持ちます。逆写像で Fin 0 の元を作ると矛盾します。"
  Hint (hidden := true) "入力例：`exact Fin.elim0 (e.symm 0)`。変数名は画面に合わせてください。"
  exact Fin.elim0 (e.symm 0)


Conclusion "空の集合と全単射になる番号の集合も空です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 n と全単射 e を導入します。 Lean：`intro n e`\n2. 現在のゴールに対応する証明操作を行う。 n が0か後続かに場合分けします。 Lean：`cases n`\n3. 両辺が定義上等しいことを確認する。 n=0 の場合は反射律です。 Lean：`rfl`\n4. 得られた証明を現在の結論に適用する。 後続の Fin は0を持ちます。逆写像で Fin 0 の元を作ると矛盾します。 Lean：`exact Fin.elim0 (e.symm 0)`"
