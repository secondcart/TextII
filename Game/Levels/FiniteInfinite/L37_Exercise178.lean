import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 37
Title "演習17.8-A：三元集合と二元集合"

Introduction "三つの相異なる元を Fin 3、二つを Fin 2 として表します。"

/-- 演習17.8-A：三元集合と二元集合。 -/
Statement : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  Hint "全単射が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "その全単射を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint (strict := true) "命題17.2から番号の個数が等しいことを得ます。"
  Hint (hidden := true) "入力例：`have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e`。変数名は画面に合わせてください。"
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  Hint "矛盾する数値の等号を処理します。"
  Hint (hidden := true) "入力例：`norm_num at heq`。変数名は画面に合わせてください。"
  norm_num at heq

NewTheorem TextII.posNatInfinite

Conclusion "有限集合は異なる個数の番号の集合と全単射になりません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全単射が存在すると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 その全単射を取り出します。 Lean：`rcases h with ⟨e⟩`\n3. 後で利用する中間結果を証明する。 命題17.2から番号の個数が等しいことを得ます。 Lean：`have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e`\n4. 具体的な数値を計算する。 矛盾する数値の等号を処理します。 Lean：`norm_num at heq`"
