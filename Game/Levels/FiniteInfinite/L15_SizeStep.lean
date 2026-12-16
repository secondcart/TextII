import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 15
Title "命題17.2：帰納段階"

Introduction "Fin (m+1) は空ではありません。n が0なら矛盾し、後続なら前問の定理を適用します。"

/-- 命題17.2：帰納段階。 -/
Statement (m : ℕ) (ih : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n) : ∀ n : ℕ, (Fin (m + 1) ≃ Fin n) → m + 1 = n := by
  Hint "n と全単射 e を導入します。"
  Hint (hidden := true) "入力例：`intro n e`。変数名は画面に合わせてください。"
  intro n e
  Hint "n が0か後続かに分けます。"
  Hint (hidden := true) "入力例：`cases n`。変数名は画面に合わせてください。"
  cases n
  Hint "0 を e で送ると Fin 0 の元が得られるため矛盾します。"
  Hint (hidden := true) "入力例：`exact Fin.elim0 (e 0)`。変数名は画面に合わせてください。"
  exact Fin.elim0 (e 0)
  Hint "後続の場合は前問の帰納段階を使います。二番目の引数は e から推論できます。"
  Hint (hidden := true) "入力例：`exact TextII.finSizeSuccSucc m _ ih e`。変数名は画面に合わせてください。"
  exact TextII.finSizeSuccSucc m _ ih e

NewTheorem TextII.finSizeSuccSucc

Conclusion "基底と帰納段階を組み合わせる準備ができました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 n と全単射 e を導入します。 Lean：`intro n e`\n2. 現在のゴールに対応する証明操作を行う。 n が0か後続かに分けます。 Lean：`cases n`\n3. 得られた証明を現在の結論に適用する。 0 を e で送ると Fin 0 の元が得られるため矛盾します。 Lean：`exact Fin.elim0 (e 0)`\n4. 得られた証明を現在の結論に適用する。 後続の場合は前問の帰納段階を使います。二番目の引数は e から推論できます。 Lean：`exact TextII.finSizeSuccSucc m _ ih e`"
